module

public import Engel.CentralPowers

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G] {c k : ℕ}

/-- A maximal quotient retaining a specified element has that
element in every nontrivial normal subgroup. -/
theorem separate_normal {x : G} (ne : x ≠ 1) :
    ∃ N : Subgroup G, ∃ _ : N.Normal, QuotientGroup.mk' N x ≠ 1 ∧
      ∀ M : Subgroup (G ⧸ N), M.Normal → M ≠ ⊥ → QuotientGroup.mk' N x ∈ M := by
  let S := {N : Subgroup G | N.Normal ∧ x ∉ N}
  have chain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ M ∈ S, ∀ z ∈ C, z ≤ M := by
    intro C hC hc y hy
    have hn : C.Nonempty := ⟨y,hy⟩
    refine ⟨sSup C,⟨⟨?_⟩,?_⟩,fun _ h => le_sSup h⟩
    · intro a ha g
      obtain ⟨M,hM,m⟩ := (mem_sSup_of_directedOn hn hc.directedOn).mp ha
      exact le_sSup hM ((hC hM).1.conj_mem _ m g)
    intro hx
    obtain ⟨M,hM,m⟩ := (mem_sSup_of_directedOn hn hc.directedOn).mp hx
    exact (hC hM).2 m
  obtain ⟨N,_,hN,hmax⟩ := zorn_le_nonempty₀ S chain ⊥ ⟨inferInstance,by simpa⟩
  have hn : N.Normal := hN.1
  let q := QuotientGroup.mk' N
  refine ⟨N,hn,fun h => hN.2 ((QuotientGroup.eq_one_iff _).mp h),?_⟩
  intro M hm hne
  by_contra miss
  have hb : comap q ⊥ = N := QuotientGroup.ker_mk' N
  have le : N ≤ M.comap q := hb.ge.trans (comap_mono bot_le)
  exact hne (comap_injective (QuotientGroup.mk'_surjective N)
    ((le_antisymm (hmax ⟨inferInstance,miss⟩ le) le).trans hb.symm))

theorem nilpotent_residual (H : Type) [Group H] [Group.FG H] [Group.IsNilpotent H] :
    Group.ResiduallyFinite H := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  obtain ⟨N,hn,ne,hit⟩ := separate_normal hx
  have fin := finite_of_torsion_center (H ⧸ N)
    (Group.fg_of_surjective (QuotientGroup.mk'_surjective N)) (monolith_center ne hit)
  exact ⟨H ⧸ N,inferInstance,fin,QuotientGroup.mk' N,ne⟩

theorem truncation (G : Type) [Group G] (n : ℕ) :
    (⊤ : Subgroup (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n)).lowerCentralSeries n = ⊥ := by
  let N := (⊤ : Subgroup G).lowerCentralSeries n
  let q := QuotientGroup.mk' N
  have h : N.map q = ⊥ := N.map_eq_bot_iff.mpr (QuotientGroup.ker_mk' N).ge
  unfold N at h
  rwa [map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr
    (QuotientGroup.mk'_surjective _)] at h

/-- The finite residual of a finitely generated Engel group equals
the intersection of its lower central terms. -/
theorem residual_lower [Group.FG G] (law : Law k G) (x : G) :
    x ∈ residual G ↔ ∀ n, x ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
  constructor
  · intro hx n
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    let q := QuotientGroup.mk' N
    have fg := Group.fg_of_surjective (QuotientGroup.mk'_surjective N)
    have nil : Group.IsNilpotent (G ⧸ N) := nilpotent_iff_lowerCentralSeries.mpr ⟨n,truncation G n⟩
    have := nilpotent_residual (G ⧸ N)
    apply (QuotientGroup.eq_one_iff x).mp
    apply Group.eq_one_of_forall_finiteIndexNormalSubgroup
    intro M
    let f := (QuotientGroup.mk' M.toSubgroup).comp q
    exact (QuotientGroup.eq_one_iff _).mp (show f x = 1 from
      hx f.ker inferInstance (finiteIndex_ker f))
  intro hx N hn hi
  obtain ⟨n,h⟩ := nilpotent_iff_lowerCentralSeries.mp
    (finite_nilpotent (push_law _ (QuotientGroup.mk'_surjective N) law))
  exact (QuotientGroup.eq_one_iff _).mp (class_map (QuotientGroup.mk' N) h (hx n))

end Engel
