module

public import Engel.Saturation
public import Engel.Action

@[expose] public section

namespace Engel
open Subgroup

variable {G : Type} [Group G] {c p : ℕ}

/-- The elementary-subgroup facts from Section 2.1 used here.
The rigidity clause says that a conjugate of a translation with the
same pair of ends has a conjugator preserving that pair. -/
structure ElementaryData (G : Type) [Group G] where
  E : G → Subgroup G
  cyclic : ∀ g, ¬ IsOfFinOrder g → Group.IsVirtuallyCyclic (E g)
  contains : ∀ g, ¬ IsOfFinOrder g → g ∈ E g
  maximal : ∀ g, ¬ IsOfFinOrder g → ∀ F : Subgroup G,
    Group.IsVirtuallyCyclic F → g ∈ F → F ≤ E g
  rigidity : ∀ g, ¬ IsOfFinOrder g → ∀ h, h⁻¹*g*h ∈ E g → h ∈ E g
  torsion : ∀ F : Subgroup G, Group.IsVirtuallyCyclic F →
    ∃ K : Subgroup G, Finite K ∧ ∀ u ∈ F, IsOfFinOrder u → u ∈ K

theorem periodic_conjugate (u g : G) (F : Subgroup G) [Finite F]
    (hu : u ∈ F) (hg : g ∈ normalizer (F : Set G)) :
    ∃ n : ℕ, 0 < n ∧ orbit u g n = u := by
  have mem (i : ℕ) : orbit u g i ∈ F := by
    induction i with
    | zero => simpa [orbit] using hu
    | succ i ih =>
      have h := (mem_normalizer_iff.mp ((normalizer (F : Set G)).inv_mem hg) _).mp ih
      rwa [inv_inv,orbit_succ] at h
  let a : ℕ → F := fun i => ⟨_,mem i⟩
  have hn : ¬ Function.Injective a := fun inj => (inferInstance : Infinite ℕ).not_finite
    (Finite.of_injective _ inj)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,he,hne⟩ := hn
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ a i = a j :=
    (lt_or_gt_of_ne hne).elim (fun h => ⟨i,j,h,he⟩) (fun h => ⟨j,i,h,he.symm⟩)
  have eq : orbit u g i = orbit u g j := congrArg Subtype.val e
  refine ⟨j-i,by omega,?_⟩
  apply (MulAut.conj (g^i)⁻¹).injective
  rw [MulAut.conj_apply,MulAut.conj_apply,inv_inv]
  change _ = orbit u g i
  rw [eq]
  unfold orbit
  conv_rhs => rw [← Nat.sub_add_cancel lt.le,pow_add]
  group

theorem elementary_window (e : ElementaryData G) (hist : History c p G)
    {u g : G} (hg : ¬ IsOfFinOrder g)
    (vc : Group.IsVirtuallyCyclic (spanMarks (window u g c))) : u ∈ e.E g := by
  let F := spanMarks (window u g c)
  have h₀ : u ∈ F := by
    exact subset_closure ⟨0,by simp [window,orbit]⟩
  by_cases ht : IsOfFinOrder u
  · obtain ⟨K,hK,sub⟩ := e.torsion F vc
    have le : F ≤ K := by
      apply (closure_le _).mpr
      rintro _ ⟨i,rfl⟩
      apply sub _ (subset_closure ⟨i,rfl⟩)
      obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
      apply isOfFinOrder_iff_pow_eq_one.mpr
      let t := MulAut.conj (g^(min i (c+1)))⁻¹
      have he : window u g c i = t u := by simp only [window,orbit,t,MulAut.conj_apply,inv_inv]
      exact ⟨n,hn,by rw [he,← map_pow,h,map_one]⟩
    have : Finite F := Finite.of_injective (inclusion le) (inclusion_injective le)
    obtain ⟨n,hn,h⟩ := periodic_conjugate u g F h₀ (one_letter hist u g)
    have hgn : ¬ IsOfFinOrder (g^n) := fun hfin => hg (IsOfFinOrder.of_pow hfin hn.ne')
    have eq : u⁻¹ * g^n * u = g^n := by
      unfold orbit at h
      calc
        _ = u⁻¹ * (g^n * u) := by group
        _ = u⁻¹ * (u * g^n) := by rw [show g^n*u = u*g^n from (inv_mul_eq_iff_eq_mul.mp
          (by rw [← mul_assoc]; exact h : (g^n)⁻¹ * (u * g^n) = u)).symm]
        _ = _ := by group
    have h₁ := e.rigidity _ hgn u (eq.symm ▸ e.contains _ hgn)
    have h₂ := e.rigidity _ hgn g (by
      rw [show g⁻¹*g^n*g = g^n by group]
      exact e.contains _ hgn)
    exact e.maximal _ hg _ (e.cyclic _ hgn) h₂ h₁
  have h₁ : g⁻¹*u*g ∈ F := subset_closure ⟨1,by simp [window,orbit]⟩
  have h₂ := e.rigidity u ht g (e.maximal u ht F vc h₀ h₁)
  exact e.maximal g hg _ (e.cyclic u ht) h₂ (e.contains u ht)

end Engel
