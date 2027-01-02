module

public import Engel.Transport

@[expose] public section

/-! The two-turn test for a free product. A nonempty cyclically
reduced word with different end factors has powers of unbounded
length. Hence, after a nonempty tail starting in the other factor
has been fixed, at most one leading coefficient gives torsion. -/
namespace Engel.Factors
open Subgroup

variable {C : Type} [Group C] [DecidableEq C] {i : Bool} {a b : C} {x z : Star C}

theorem torsion_ends (h : IsOfFinOrder x) : first x⁻¹ = first x := by
  by_contra hn
  have ne : x ≠ 1 := by rintro rfl; simp at hn
  have pos : 0 < len x := Nat.pos_of_ne_zero (mt len_zero ne)
  have grow (n : ℕ) : 0 < len (x^(n+1)) ∧ first (x^(n+1)) = first x := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ']
      obtain ⟨e,f⟩ := separated (show first x⁻¹ ≠ first (x^(n+1)) by rwa [ih.2])
      exact ⟨by rw [e]; omega,f ne⟩
  obtain ⟨n,hn',e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  cases n with
  | zero => omega
  | succ n =>
    have g := (grow n).1
    rw [e,len_one] at g
    omega

theorem cyclic_turn (hz : z ≠ 1) (u : first z ≠ some i) (v : first z⁻¹ ≠ some i)
    (h : IsOfFinOrder (inc i a * z)) : a = 1 := by
  by_contra ha
  have e := torsion_ends h
  rw [(prefix_len ha u).2,mul_inv_rev,← map_inv] at e
  have f : first (inc i a⁻¹) = some i := by
    simpa only [mul_one] using
      (prefix_len (i := i) (y := (1 : Star C)) (inv_ne_one.mpr ha)
        (by rw [first,word_one]; exact nofun)).2
  have he := (separated (show first (z⁻¹)⁻¹ ≠ first (inc i a⁻¹) by rwa [inv_inv,f])).2
    (inv_ne_one.mpr hz)
  exact v (he.symm.trans e)

theorem unique_lead (hz : z ≠ 1) (u : first z ≠ some i)
    (h : IsOfFinOrder (inc i a * z)) (k : IsOfFinOrder (inc i b * z)) : a = b := by
  by_cases v : first z⁻¹ = some i
  case neg => exact (cyclic_turn hz u v h).trans (cyclic_turn hz u v k).symm
  obtain ⟨j,c,w,hc,hw,e,f,_⟩ := (split_first z⁻¹).resolve_left (inv_ne_one.mpr hz)
  obtain rfl := Option.some.inj (v.symm.trans f)
  have ez : z = w⁻¹ * inc i c⁻¹ := by rw [map_inv,← mul_inv_rev,← e,inv_inv]
  have f' : first (inc i c⁻¹) = some i := by
    simpa only [mul_one] using
      (prefix_len (i := i) (y := (1 : Star C)) (inv_ne_one.mpr hc)
        (by rw [first,word_one]; exact nofun)).2
  have hw' : w⁻¹ ≠ 1 := by
    intro eq
    rw [ez,eq,one_mul,f'] at u
    contradiction
  have hw₁ : first w⁻¹ ≠ some i := by
    have he := (separated (show first (w⁻¹)⁻¹ ≠ first (inc i c⁻¹) by rwa [inv_inv,f'])).2 hw'
    rwa [ez,he] at u
  have force (d : C) (hd : IsOfFinOrder (inc i d * z)) : c⁻¹*d = 1 := by
    apply cyclic_turn hw' hw₁ (by rwa [inv_inv])
    have hg := NC.order_map (MulAut.conj (inc i c⁻¹)).toMonoidHom hd
    change IsOfFinOrder (inc i c⁻¹ * (inc i d * z) * (inc i c⁻¹)⁻¹) at hg
    rwa [ez,← mul_assoc,← map_mul,mul_assoc,mul_inv_cancel_right] at hg
  exact mul_left_cancel ((force a h).trans (force b k).symm)

theorem same_factor (ha : a ≠ 1) (h : IsOfFinOrder x) (k : IsOfFinOrder (inc i a * x)) :
    x ∈ (inc i).range := by
  by_cases hx : x = 1
  · rw [hx]; exact one_mem _
  by_cases hf : first x = some i
  case neg =>
    exact False.elim (ha (cyclic_turn hx hf (by rwa [torsion_ends h]) k))
  obtain ⟨j,b,z,_,hz,e,f,_⟩ := (split_first x).resolve_left hx
  obtain rfl := Option.some.inj (hf.symm.trans f)
  rw [e] at h k ⊢
  rw [← mul_assoc,← map_mul] at k
  by_cases he : z = 1
  · exact ⟨b,by rw [he,mul_one]⟩
  exact False.elim (ha (mul_right_cancel ((unique_lead he hz k h).trans (one_mul b).symm)))

omit [DecidableEq C] in
theorem pairwise_factor (A : Set (Star C)) (h : ∀ x ∈ A, IsOfFinOrder x)
    (k : ∀ x ∈ A, ∀ y ∈ A, IsOfFinOrder (x*y)) :
    ∃ (g : Star C) (i : Bool), ∀ x ∈ A, g*x*g⁻¹ ∈ (inc i).range := by
  classical
  by_cases all : ∀ x ∈ A, x = 1
  · exact ⟨1,false,fun x hx => by rw [all x hx]; simp⟩
  push Not at all
  obtain ⟨x,hx,ne⟩ := all
  have : Finite (zpowers x) := Nat.finite_of_card_ne_zero
    (by rw [Nat.card_zpowers]; exact (h x hx).orderOf_pos.ne')
  obtain ⟨g,i,hg⟩ := finite_factor (zpowers x)
  obtain ⟨a,e⟩ := hg x (mem_zpowers _)
  have ha : a ≠ 1 := by
    intro he
    rw [he,map_one] at e
    exact ne ((MulAut.conj g).injective (e.symm.trans (map_one _).symm))
  refine ⟨g,i,fun y hy => same_factor ha (NC.order_map (MulAut.conj g).toMonoidHom (h y hy)) ?_⟩
  rw [e,show g*x*g⁻¹*(g*y*g⁻¹) = g*(x*y)*g⁻¹ by group]
  exact NC.order_map (MulAut.conj g).toMonoidHom (k x hx y hy)

end Engel.Factors
