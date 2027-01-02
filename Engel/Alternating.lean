module

public import Engel.FreeFactors

@[expose] public section

namespace Engel.Factors

def side (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => side (!b) n

theorem side_next (b : Bool) (n : ℕ) : side b (n+1) = !(side b n) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => exact ih (!b)

theorem side_add (b : Bool) (m n : ℕ) : side b (m+n) = side (side b m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,side_next,ih,side_next]

variable {G : Type} [Group G]

/-- Ordered product of the first n terms. -/
def partialProd (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => partialProd f n * f n

theorem partial_head (f : ℕ → G) (n : ℕ) :
    partialProd f (n+1) = f 0 * partialProd (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [partialProd]
  | succ n ih => rw [partialProd,ih,partialProd,mul_assoc]

theorem partial_congr {f h : ℕ → G} {k : ℕ} (e : ∀ i < k, f i = h i) :
    partialProd f k = partialProd h k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [partialProd,partialProd,ih (fun i l => e _ (by omega)),e k (by omega)]

theorem partial_repeat (f : ℕ → G) (k : ℕ) (n : ℕ) :
    partialProd (fun i => f (i%k)) (k*n) = (partialProd f k)^n := by
  let w := fun i => f (i%k)
  have more (m j : ℕ) : partialProd w (k*m+j) = partialProd w (k*m)*partialProd w j := by
    induction j with
    | zero => simp [partialProd]
    | succ j ih =>
      have e : w (k*m+j) = w j := by unfold w; rw [Nat.mul_add_mod]
      rw [← Nat.add_assoc,partialProd,e,ih,partialProd,mul_assoc]
  change partialProd w (k*n) = _
  induction n with
  | zero => simp [partialProd]
  | succ n ih =>
    have e : partialProd w k = partialProd f k :=
      partial_congr fun i l => congrArg f (Nat.mod_eq_of_lt l)
    rw [Nat.mul_succ,more,ih,e,pow_succ]

theorem side_periodic {b : Bool} {k : ℕ} (hk : 0 < k) (e : side b k = b) (n : ℕ) :
    side b (n%k) = side b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases lt : n < k
    · rw [Nat.mod_eq_of_lt lt]
    have l : k ≤ n := by omega
    rw [Nat.mod_eq_sub_mod l,ih (n-k) (by omega)]
    exact (by rw [side_add,e] : side b (k+(n-k)) = side b (n-k)).symm.trans
      (by rw [Nat.add_sub_of_le l])

variable {C : Type} [Group C] [DecidableEq C]

theorem single_first {a : C} (h : a ≠ 1) (b : Bool) :
    len (inc b a) = 1 ∧ first (inc b a) = some b := by
  have e := prefix_len (i := b) (y := (1 : Star C)) h (by rw [first,word_one]; exact nofun)
  simpa only [mul_one,len_one] using e

theorem last_tail {a : C} {b : Bool} {w : Star C} (h : a ≠ 1)
    (t : first w ≠ some b) (ne : w ≠ 1) :
    first (inc b a*w)⁻¹ = first w⁻¹ := by
  rw [mul_inv_rev,← map_inv]
  apply (separated (x := w⁻¹) (y := inc b a⁻¹) ?_).2 (inv_ne_one.mpr ne)
  rw [inv_inv,(single_first (inv_ne_one.mpr h) b).2]
  exact t

/-- A normal form in the actual free product, read in either direction. -/
theorem spelling (w : Star C) (ne : w ≠ 1) :
    ∃ b : Bool, first w = some b ∧ first w⁻¹ = some (!(side b (len w))) ∧
      ∃ f : ℕ → C, (∀ i < len w, f i ≠ 1) ∧
        partialProd (fun i => inc (side b i) (f i)) (len w) = w := by
  obtain ⟨b,a,y,ha,hy,e,hf,hl⟩ := (split_first w).resolve_left ne
  refine ⟨b,hf,?_⟩
  by_cases he : y = 1
  · rw [he,mul_one] at e
    rw [e,(single_first ha b).1]
    exact ⟨by rw [← map_inv,(single_first (inv_ne_one.mpr ha) b).2]; simp [side],
      fun _ => a,fun _ _ => ha,by simp [partialProd,side]⟩
  obtain ⟨j,hj,back,f,good,prod⟩ := spelling y he
  have hjb : j = !b := by cases b <;> cases j <;> simp_all
  subst j
  constructor
  · rw [hl,e,last_tail ha hy he,back,side]
  let k : ℕ → C := fun i => Nat.casesOn i a f
  refine ⟨k,?_,?_⟩
  · rintro (_|i) hi
    · exact ha
    exact good i (by omega)
  rw [hl,partial_head,show inc (side b 0) (k 0) = inc b a from rfl]
  change inc b a * partialProd (fun i => inc (side (!b) i) (f i)) (len y) = w
  rw [prod,e]
termination_by len w
decreasing_by omega

def CyclicWord (w : Star C) : Prop := 2 ≤ len w ∧ first w ≠ first w⁻¹

theorem cyclic_spelling {w : Star C} (h : CyclicWord w) :
    ∃ b : Bool, side b (len w) = b ∧ ∃ f : ℕ → C, (∀ i < len w, f i ≠ 1) ∧
      partialProd (fun i => inc (side b i) (f i)) (len w) = w := by
  have ne : w ≠ 1 := by rintro rfl; exact h.2 (by simp)
  obtain ⟨b,hb,hc,d⟩ := spelling w ne
  have t := h.2
  rw [hb,hc] at t
  exact ⟨b,by revert t; generalize side b (len w) = j; cases b <;> cases j <;> simp,d⟩

theorem cyclic_reduction (w : Star C) (ne : w ≠ 1) :
    (∃ b : Bool, ∃ a : C, a ≠ 1 ∧ IsConj w (inc b a)) ∨
    ∃ z, IsConj w z ∧ CyclicWord z := by
  obtain ⟨b,a,y,ha,hy,e,hf,hl⟩ := (split_first w).resolve_left ne
  by_cases he : y = 1
  · rw [he,mul_one] at e
    exact Or.inl ⟨b,a,ha,e ▸ IsConj.refl _⟩
  by_cases endeq : first w = first w⁻¹
  · have last : first y⁻¹ = some b := by rw [← hf,endeq,e,last_tail ha hy he]
    have drop := prefix_bound a⁻¹ last
    rw [map_inv,← mul_inv_rev,len_inv,len_inv] at drop
    have co : IsConj w (y*inc b a) := isConj_iff.mpr ⟨(inc b a)⁻¹,by rw [e]; group⟩
    have nz : y*inc b a ≠ 1 := by
      intro h
      apply ne
      obtain ⟨z,hz⟩ := isConj_iff.mp co.symm
      rw [← hz,h]; group
    rcases cyclic_reduction _ nz with ⟨i,d,nd,eq⟩|⟨z,eq,cyc⟩
    · exact Or.inl ⟨i,d,nd,co.trans eq⟩
    exact Or.inr ⟨z,co.trans eq,cyc⟩
  exact Or.inr ⟨w,IsConj.refl _,by
    have nz : len y ≠ 0 := fun t => he (len_zero t)
    exact ⟨by omega,endeq⟩⟩
termination_by len w
decreasing_by
  have le := prefix_bound a⁻¹ last
  rw [map_inv,← mul_inv_rev,len_inv,len_inv] at le
  omega

end Engel.Factors
