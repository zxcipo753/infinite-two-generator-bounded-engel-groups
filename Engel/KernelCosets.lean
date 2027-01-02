module

public import Engel.FiniteRadical
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Finite

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G] {K H : Subgroup G} {x y z w g : G}

/-- Compare representatives without assuming that K is normal in G. -/
def ModK (K : Subgroup G) (x y : G) := x*y⁻¹ ∈ K

namespace ModK

theorem refl (K : Subgroup G) (x : G) : ModK K x x := by simp [ModK]

theorem symm (h : ModK K x y) : ModK K y x := by
  simpa only [ModK,mul_inv_rev,inv_inv] using K.inv_mem (show x*y⁻¹ ∈ K from h)

theorem trans (h : ModK K x y) (k : ModK K y z) : ModK K x z := by
  unfold ModK at *
  simpa only [mul_assoc,inv_mul_cancel_left] using K.mul_mem h k

theorem mul (h : ModK K x y) (k : ModK K z w) (ny : y ∈ normalizer (K : Set G)) :
    ModK K (x*z) (y*w) := by
  unfold ModK at *
  rw [show x*z*(y*w)⁻¹ = x*y⁻¹ * (y*(z*w⁻¹)*y⁻¹) by group]
  exact K.mul_mem h ((mem_normalizer_iff.mp ny _).mp k)

theorem pow (h : ModK K x y) (ny : y ∈ normalizer (K : Set G)) (n : ℕ) :
    ModK K (x^n) (y^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact refl _ _
  | succ n ih => rw [pow_succ',pow_succ' y]; exact h.mul ih ny

theorem conj (h : ModK K x y) (ng : g ∈ normalizer (K : Set G)) :
    ModK K (MulAut.conj g x) (MulAut.conj g y) := by
  unfold ModK
  rw [← map_inv,← map_mul]
  exact (mem_normalizer_iff.mp ng _).mp h

theorem mem (h : ModK K x y) (sub : K ≤ H) (hy : y ∈ H) : x ∈ H := by
  simpa only [inv_mul_cancel_right] using H.mul_mem (sub (show x*y⁻¹ ∈ K from h)) hy

theorem rotate_twice {j i : ℕ} (ng : g ∈ normalizer (K : Set G))
    (nx : x ∈ normalizer (K : Set G))
    (h : ModK K (MulAut.conj g x) (y^i)) (k : ModK K (MulAut.conj g y) (x^j)) :
    ModK K (MulAut.conj (g^2) x) (x^(j*i)) := by
  rw [pow_two,map_mul,MulAut.mul_apply,pow_mul]
  have f := h.conj ng
  rw [map_pow] at f
  exact f.trans (k.pow ((normalizer _).pow_mem nx j) _)

theorem iterate {i : ℕ} (ng : g ∈ normalizer (K : Set G))
    (nx : x ∈ normalizer (K : Set G)) (h : ModK K (MulAut.conj g x) (x^i)) (n : ℕ) :
    ModK K (MulAut.conj (g^n) x) (x^(i^n)) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,pow_one,map_one,MulAut.one_apply]
    exact refl _ _
  | succ n ih =>
    rw [pow_succ',map_mul,MulAut.mul_apply,pow_succ' i,pow_mul]
    have f := ih.conj ng
    rw [map_pow (MulAut.conj g) x] at f
    exact f.trans (h.pow ((normalizer _).pow_mem nx i) _)

/-- In characteristic p the p-th iterate of a power map induces
that same power map. A conjugator of order dividing p therefore
acts trivially on this cyclic section. -/
theorem fixed {i p : ℕ} (prime : p.Prime) (ng : g ∈ normalizer (K : Set G))
    (nx : x ∈ normalizer (K : Set G)) (h : ModK K (MulAut.conj g x) (x^i))
    (hg : g^p = 1) (hx : x^p = 1) : ModK K (MulAut.conj g x) x := by
  have : Fact p.Prime := ⟨prime⟩
  have eq : i^p ≡ i [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by rw [Nat.cast_pow,ZMod.pow_card])
  have f := h.iterate ng nx p
  rw [hg,map_one,MulAut.one_apply,pow_eq_pow_of_modEq eq hx] at f
  exact h.trans f.symm

end ModK

theorem split_normalized (norm : H ≤ normalizer (K : Set G)) (m : g ∈ K ⊔ H) :
    ∃ k ∈ K, ∃ h ∈ H, k*h = g := by
  change g ∈ ((K ⊔ H : Subgroup G) : Set G) at m
  rw [coe_mul_of_right_le_normalizer_left _ _ norm] at m
  exact m

theorem finite_join [Finite K] [Finite H] (norm : H ≤ normalizer (K : Set G)) :
    Finite (K ⊔ H : Subgroup G) := by
  change Finite ↥((K ⊔ H : Subgroup G) : Set G)
  apply Set.finite_coe_iff.mpr
  rw [coe_mul_of_right_le_normalizer_left _ _ norm]
  exact (Set.finite_coe_iff.mp (inferInstance : Finite K)).mul
    (Set.finite_coe_iff.mp (inferInstance : Finite H))

theorem adjoin_normalized [Finite K] (ng : g ∈ normalizer (K : Set G)) (fg : IsOfFinOrder g)
    (nx : x ∈ normalizer (K : Set G)) (h : ModK K (MulAut.conj g x) x) :
    x ∈ normalizer ((K ⊔ zpowers g : Subgroup G) : Set G) := by
  have := fg.finite_zpowers
  have := finite_join (zpowers_le.mpr ng)
  apply normalizes_finite
  change K ⊔ zpowers g ≤ (K ⊔ zpowers g : Subgroup G).comap (MulAut.conj x).toMonoidHom
  refine sup_le (fun y hy => (show K ≤ K ⊔ zpowers g from le_sup_left)
    ((mem_normalizer_iff.mp nx y).mp hy)) (zpowers_le.mpr ?_)
  change x*g*x⁻¹ ∈ K ⊔ zpowers g
  have k : x*g*x⁻¹*g⁻¹ ∈ K := by
    simpa only [MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc] using
      (show x*(MulAut.conj g x)⁻¹ ∈ K from h.symm)
  exact ModK.mem (K := K) (y := g) k le_sup_left
    ((show zpowers g ≤ K ⊔ zpowers g from le_sup_right) (mem_zpowers _))

end Engel
