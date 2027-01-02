module

public import Engel.AdditionalAlgebra
public import Engel.DerivedBounds

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G]

/-- In a finitely generated group with torsion center, a central
element modulo the center has a positive power in the center. -/
theorem central_power_mod_center [Group.FG G] (tors : ∀ x ∈ center G, IsOfFinOrder x)
    (x : G) (h : QuotientGroup.mk' (center G) x ∈ center (G ⧸ center G)) :
    ∃ n : ℕ, 0 < n ∧ x^n ∈ center G := by
  classical
  let q := QuotientGroup.mk' (center G)
  let f := fun y => y*x*y⁻¹*x⁻¹
  have cen (y : G) : f y ∈ center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (y*x*y⁻¹*x⁻¹) = 1
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,mem_center_iff.mp h (q y)]
    unfold q; group
  obtain ⟨S,gen,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  let n := ∏ y ∈ fin.toFinset, orderOf (f y)
  refine ⟨n,Finset.prod_pos (fun y _ => orderOf_pos_iff.mpr (tors _ (cen y))),?_⟩
  have c : x^n ∈ centralizer S := by
    apply mem_centralizer_iff.mpr
    intro y hy
    have a : (f y)^n = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (Finset.dvd_prod_of_mem (fun z => orderOf (f z)) (fin.mem_toFinset.mpr hy))
    have e : Commute (f y) x := (mem_center_iff.mp (cen y) x).symm
    have b : y*x*y⁻¹ = f y*x := by unfold f; group
    have m : y*x^n*y⁻¹ = x^n := by rw [← conj_pow,b,e.mul_pow,a,one_mul]
    exact mul_inv_eq_iff_eq_mul.mp m
  rw [← centralizer_closure,gen] at c
  exact mem_center_iff.mpr fun g => mem_centralizer_iff.mp c g (mem_top _)

theorem finite_of_torsion_center (H : Type) [Group H] [Group.IsNilpotent H] :
    Group.FG H → (∀ x ∈ center H, IsOfFinOrder x) → Finite H := by
  apply Group.nilpotent_center_quotient_ind (P := fun K _ _ =>
    Group.FG K → (∀ x ∈ center K, IsOfFinOrder x) → Finite K) H
  case hbase => intro K _ _ _ _; infer_instance
  case hstep =>
    intro K _ _ ih fg tors
    have sur := QuotientGroup.mk'_surjective (center K)
    have fin : Finite (K ⧸ center K) := by
      apply ih (Group.fg_of_surjective sur)
      intro z hz
      obtain ⟨x,rfl⟩ := sur z
      obtain ⟨n,pos,e⟩ := central_power_mod_center tors x hz
      refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,pos,?_⟩
      rw [← map_pow]; exact (QuotientGroup.eq_one_iff (x^n)).mpr e
    apply nil_torsion_finite K fg
    intro x
    obtain ⟨n,pos,e⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (isOfFinOrder_of_finite (QuotientGroup.mk' (center K) x))
    rw [← map_pow] at e
    exact IsOfFinOrder.of_pow (tors _ ((QuotientGroup.eq_one_iff _).mp e)) pos.ne'

/-- A nonidentity element cannot lie in every nontrivial normal
subgroup if there is a central infinite cyclic subgroup. -/
theorem monolith_center {a : G} (ne : a ≠ 1)
    (hit : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → a ∈ N) :
    ∀ x ∈ center G, IsOfFinOrder x := by
  intro x hx
  by_contra inf
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr inf
  have h (n : ℤ) (hn : n ≠ 0) : ∃ j : ℤ, (x^n)^j = a := by
    refine hit (zpowers (x^n)) (normal_of_le_center (zpowers_le.mpr
      ((center G).zpow_mem hx n))) ?_
    intro e
    have u : x^n ∈ (⊥ : Subgroup G) := e ▸ mem_zpowers _
    exact hn (inj ((mem_bot.mp u).trans (zpow_zero x).symm))
  obtain ⟨k,hk⟩ := h 1 one_ne_zero
  rw [zpow_one] at hk
  obtain ⟨j,hj⟩ := h (|k|+1) (by have := abs_nonneg k; omega)
  rw [← zpow_mul] at hj
  have d : |k|+1 ∣ k := ⟨j,(inj (hj.trans hk.symm)).symm⟩
  have kn : k ≠ 0 := by rintro rfl; rw [zpow_zero] at hk; exact ne hk.symm
  have hdiv : |k|+1 ∣ |k| := by
    rcases le_total 0 k with p|p
    · simpa only [abs_of_nonneg p] using d
    convert dvd_neg.mpr d using 1
    exact abs_of_nonpos p
  have l := Int.le_of_dvd (abs_pos.mpr kn) hdiv
  omega

end Engel
