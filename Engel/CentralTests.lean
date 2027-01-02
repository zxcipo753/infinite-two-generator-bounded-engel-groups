module

public import Engel.ResidualClass

@[expose] public section

namespace Engel
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

/-- In a finitely generated group each lower central term is finitely
generated as a normal subgroup. The test set does not depend on the
normal subgroup against which the inclusion is tested. -/
theorem finite_central_tests [fg : Group.FG G] (n : ℕ) :
    ∃ S : Set G, S.Finite ∧ S ⊆ (⊤ : Subgroup G).lowerCentralSeries n ∧
      ∀ N : Subgroup G, N.Normal → S ⊆ N → (⊤ : Subgroup G).lowerCentralSeries n ≤ N := by
  obtain ⟨I,fin,f,onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  let T := Set.range (f ∘ FreeGroup.of)
  have ft : T.Finite := Set.finite_range _
  have ht : closure T = ⊤ := by
    unfold T
    rw [Set.range_comp,← MonoidHom.map_closure,FreeGroup.closure_range_of,Subgroup.map_top,
      MonoidHom.range_eq_top.mpr onto]
  induction n with
  | zero =>
    exact ⟨T,ft,fun _ _ => mem_top _,fun _ _ h => ht.ge.trans (by rw [closure_le]; exact h)⟩
  | succ n ih =>
    obtain ⟨S,fin,mem,test⟩ := ih
    refine ⟨⋃ x ∈ S, (fun y => ⁅x,y⁆) '' (T : Set G),
      fin.biUnion (fun _ _ => ft.image _),?_,?_⟩
    · intro z hz
      obtain ⟨x,hx,y,_,rfl⟩ := Set.mem_iUnion₂.mp hz
      exact commutator_mem_commutator (mem hx) (mem_top y)
    intro N normal sub
    have step : N.upperCentralSeriesStep.Normal := by
      rw [upperCentralSeriesStep_eq_comap_center]
      infer_instance
    have le : (⊤ : Subgroup G).lowerCentralSeries n ≤ N.upperCentralSeriesStep := by
      apply test _ step
      intro x hx
      rw [SetLike.mem_coe,upperCentralSeriesStep_eq_comap_center,mem_comap]
      let q := QuotientGroup.mk' N
      have gen : closure (q '' (T : Set G)) = ⊤ := by
        rw [← MonoidHom.map_closure,ht,Subgroup.map_top,MonoidHom.range_eq_top.mpr
          (QuotientGroup.mk'_surjective _)]
      have c : q x ∈ centralizer (q '' (T : Set G)) := by
        apply mem_centralizer_iff.mpr
        rintro _ ⟨y,hy,rfl⟩
        have k : ⁅x,y⁆ ∈ N := sub (Set.mem_iUnion₂.mpr ⟨x,hx,y,hy,rfl⟩)
        have m : q ⁅x,y⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr k
        rw [map_commutatorElement] at m
        exact (commutatorElement_eq_one_iff_mul_comm.mp m).symm
      rw [← centralizer_closure,gen] at c
      exact mem_center_iff.mpr fun g => mem_centralizer_iff.mp c g (mem_top _)
    exact commutator_le.mpr fun x hx y _ => (mem_upperCentralSeriesStep N x).mp (le hx) y

theorem central_layers {A : Subgroup G} {n c : ℕ}
    (lo : (⊤ : Subgroup G).lowerCentralSeries c ≤ A)
    (hi : A ≤ upperCentralSeries G n) : Group.IsNilpotent G := by
  suffices aux : ∀ i j : ℕ, (⊤ : Subgroup G).lowerCentralSeries j ≤ upperCentralSeries G i →
      Group.IsNilpotent G from aux n c (lo.trans hi)
  intro i
  induction i with
  | zero => exact fun j h => nilpotent_iff_lowerCentralSeries.mpr ⟨j,eq_bot_iff.mpr h⟩
  | succ i ih =>
    intro j hj
    exact ih (j+1) (commutator_le.mpr fun _ hx y _ => mem_upperCentralSeries_succ_iff.mp (hj hx) y)

end Engel
