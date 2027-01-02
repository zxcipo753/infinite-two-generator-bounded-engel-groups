module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Tactic.Group

@[expose] public section

/-! The two words in the paper use opposite conjugation conventions.
We define them explicitly, including their values at index zero. -/
namespace Engel
open Subgroup

def star : ℕ := 2 ^ (10 ^ 36 : ℕ)

variable {G H : Type*} [Group G] [Group H]

def e (x y : G) : ℕ → G
  | 0 => x
  | i+1 => (e x y i)⁻¹ * y⁻¹ * e x y i * y

def W (a b : G) : ℕ → G
  | 0 => b
  | i+1 => W a b i * a * (W a b i)⁻¹

def Law (n : ℕ) (G : Type*) [Group G] : Prop := ∀ x y : G, e x y n = 1

theorem map_e (f : G →* H) (x y : G) (i : ℕ) : f (e x y i) = e (f x) (f y) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [e, map_mul, map_inv, ih]

theorem map_W (f : G →* H) (a b : G) (i : ℕ) : f (W a b i) = W (f a) (f b) i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [W, map_mul, map_inv, ih]

theorem W_add (a b : G) (i j : ℕ) : W a b (i+j) = W a (W a b i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc, W, ih]; rfl

theorem W_persist {a b : G} {i j : ℕ} (h : W a b i = a) (hij : i ≤ j) :
    W a b j = a := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => simp [W, ih]

theorem e_persist {x y : G} {i j : ℕ} (h : e x y i = 1) (hij : i ≤ j) :
    e x y j = 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => simp [e, ih]

theorem bridge (x y : G) (i : ℕ) :
    e x y i = (y^i)⁻¹ * (W y (y*x⁻¹) i)⁻¹ * y^(i+1) := by
  induction i with
  | zero => simp [e, W]
  | succ i ih =>
    rw [e, ih, W, pow_succ y (i+1), pow_succ y i]
    group

theorem law_iff (n : ℕ) : Law n G ↔ ∀ a b : G, W a b n = a := by
  constructor
  · intro h a b
    have he := h (b⁻¹ * a) a
    rw [bridge, mul_inv_rev, inv_inv, mul_inv_cancel_left, pow_succ' a n] at he
    have hx : (W a b n)⁻¹ * a = 1 := by
      calc
        _ = a^n * ((a^n)⁻¹ * (W a b n)⁻¹ * (a * a^n)) * (a^n)⁻¹ := by group
        _ = 1 := by rw [he]; simp
    exact eq_of_inv_mul_eq_one hx
  · intro h x y
    rw [bridge, h, pow_succ' y n]
    group

theorem W_lower (a b : G) (i : ℕ) : W a b i * a⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries i := by
  induction i with
  | zero => exact mem_top _
  | succ i ih =>
    rw [lowerCentralSeries_succ]
    convert commutator_mem_commutator ih (mem_top a) using 1
    rw [commutatorElement_def, W]
    group

theorem W_class (a b : G) {c : ℕ} (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) :
    W a b c = a := by
  have h := W_lower a b c
  rw [hc, mem_bot, mul_inv_eq_one] at h
  exact h

/-- Equation (22) from containment in the indicated subgroup of the next stage. -/
theorem pair_filling (a b : G) (f : G →* H) (F : Subgroup H) {m c : ℕ}
    (ha : f a ∈ F) (hb : f (W a b m) ∈ F)
    (hc : (⊤ : Subgroup F).lowerCentralSeries c = ⊥) : f (W a b (m+c)) = f a := by
  have h := congrArg F.subtype (W_class (⟨f a, ha⟩ : F) ⟨_, hb⟩ hc)
  rw [map_W] at h
  rw [W_add, map_W]
  exact h

abbrev Words := FreeGroup Bool

def rels (k p : ℕ) : Set Words :=
  Set.range (fun x : Words => x ^ p) ∪ {w | ∃ x y : Words, e x y k = w}

abbrev B (k p : ℕ) := PresentedGroup (rels k p)

theorem generators (k p : ℕ) :
    closure (Set.range (PresentedGroup.of : Bool → B k p)) = ⊤ :=
  PresentedGroup.closure_range_of _

instance fg_B (k p : ℕ) : Group.FG (B k p) :=
  Group.fg_of_surjective (PresentedGroup.mk_surjective _)

theorem power_B {k p : ℕ} (x : B k p) : x^p = 1 := by
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl ⟨x,rfl⟩)

theorem law_B (k p : ℕ) : Law k (B k p) := by
  intro x y
  obtain ⟨x,rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨y,rfl⟩ := PresentedGroup.mk_surjective _ y
  rw [← map_e]
  exact PresentedGroup.one_of_mem (Or.inr ⟨x,y,rfl⟩)

theorem descend {k p : ℕ} (f : Words →* G) (hp : ∀ g : G, g^p = 1) (hk : Law k G) :
    ∃ q : B k p →* G, ∀ w, q (PresentedGroup.mk _ w) = f w := by
  have h : Subgroup.normalClosure (rels k p) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ (⟨x,rfl⟩ | ⟨x,y,rfl⟩)
    · change f (x^p) = 1
      rw [map_pow, hp]
    · change f (e x y k) = 1
      rw [map_e, hk]
  exact ⟨QuotientGroup.lift _ f (fun _ hx => h hx), fun _ => rfl⟩

theorem lowering {n k p : ℕ} (hn : n ≤ k) :
    ∃ q : B k p →* B n p, Function.Surjective q ∧
      ∀ i : Bool, q (PresentedGroup.of i) = PresentedGroup.of i := by
  obtain ⟨q,hq⟩ := descend (k := k) (p := p) (PresentedGroup.mk (rels n p)) power_B
    (fun x y => e_persist (law_B n p x y) hn)
  refine ⟨q, ?_, fun i => hq (FreeGroup.of i)⟩
  intro g
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ g
  exact ⟨_,hq w⟩

theorem prime_order {p : ℕ} (hp : p.Prime) {x : G} (hx : x^p = 1) (hn : x ≠ 1) :
    orderOf x = p :=
  (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hx)).resolve_left
    (mt orderOf_eq_one_iff.mp hn)

theorem exact_exponent [Nontrivial G] {p : ℕ} (hp : p.Prime) (h : ∀ x : G, x^p = 1) :
    Monoid.exponent G = p := by
  obtain ⟨x,hx⟩ := exists_ne (1 : G)
  refine (hp.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one h)).resolve_left ?_
  intro he
  exact hx (by simpa [he] using Monoid.pow_exponent_eq_one x)

/-- The exponent clause needs no infinitude input. -/
theorem exponent_B {k p : ℕ} (hk : 0 < k) (hp : p.Prime) : Monoid.exponent (B k p) = p := by
  have : Fact p.Prime := ⟨hp⟩
  let f : Words →* Multiplicative (ZMod p) := FreeGroup.lift (fun _ => .ofAdd 1)
  have hpow : ∀ x : Multiplicative (ZMod p), x^p = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  have hlaw : Law k (Multiplicative (ZMod p)) := by
    intro x y
    apply e_persist (i := 1) _ hk
    simp [e, mul_comm]
  obtain ⟨q,hq⟩ := descend f hpow hlaw
  have hne : q (PresentedGroup.of true) ≠ 1 := by
    rw [PresentedGroup.of, hq]
    change FreeGroup.lift _ _ ≠ _
    rw [FreeGroup.lift_apply_of]
    exact fun h => one_ne_zero (congrArg Multiplicative.toAdd h : (1 : ZMod p) = 0)
  have : Nontrivial (B k p) :=
    ⟨⟨PresentedGroup.of true, 1, fun h => hne ((congrArg q h).trans (map_one q))⟩⟩
  exact exact_exponent hp power_B

end Engel
