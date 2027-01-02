module

public import Engel.EngelAction

@[expose] public section

namespace Engel
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] {k : ℕ}

/-- Strip one layer of the acting group's lower central series by
fixing the members of a finite normal generating set one at a time. -/
theorem action_layers [Group.FG G] (law : Law k G) (c : ℕ)
    (A : Subgroup G) [A.Normal] (ab : A ≤ centralizer (A : Set G))
    (acts : (⊤ : Subgroup G).lowerCentralSeries c ≤ centralizer (A : Set G)) :
    ∃ n, A ≤ upperCentralSeries G n := by
  induction c generalizing A with
  | zero =>
    refine ⟨1,?_⟩
    rw [upperCentralSeries_one]
    exact fun x hx => mem_center_iff.mpr fun g =>
      (mem_centralizer_iff.mp (acts (mem_top g)) x hx).symm
  | succ c ih =>
    obtain ⟨S,fin,mem,test⟩ := finite_central_tests (G := G) c
    suffices aux : ∀ T : Set G, T.Finite → T ⊆ S →
        ∀ B : Subgroup G, B.Normal → B ≤ A →
        (∀ t ∈ S, t ∉ T → t ∈ centralizer (B : Set G)) →
          ∃ n, B ≤ upperCentralSeries G n from
      aux S fin (Set.Subset.rfl) A inferInstance le_rfl (fun _ ht hn => (hn ht).elim)
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty =>
      intro _ B normal sub rest
      have ab' : B ≤ centralizer (B : Set G) :=
        fun _ hx => mem_centralizer_iff.mpr fun _ hy => mem_centralizer_iff.mp (ab (sub hx)) _ (sub hy)
      exact ih B ab' (test _ inferInstance (fun t ht => rest t ht (Set.notMem_empty _)))
    | @insert t T _ _ prev =>
      intro all B normal sub rest
      have ht := mem (all (Set.mem_insert t T))
      have ct (g : G) : ⁅t⁻¹,g⁆ ∈ centralizer (B : Set G) := by
        have u := acts (commutator_mem_commutator (inv_mem ht) (mem_top g))
        exact mem_centralizer_iff.mpr fun _ hy => mem_centralizer_iff.mp u _ (sub hy)
      let C := B ⊓ centralizer {t}
      have normalC : C.Normal := fixed_normal ct
      obtain ⟨n,hn⟩ := prev (Set.Subset.trans (Set.subset_insert t T) all) C normalC
        (inf_le_left.trans sub) (by
          intro x hx out
          apply mem_centralizer_iff.mpr
          intro y hy
          by_cases e : x = t
          · subst x; exact mem_centralizer_singleton_iff.mp hy.2
          exact mem_centralizer_iff.mp (rest x hx (by simp [out,e])) _ hy.1)
      exact ⟨n*k,fixed_bound law (fun _ hx => mem_centralizer_iff.mpr fun _ hy =>
        mem_centralizer_iff.mp (ab (sub hx)) _ (sub hy)) ct hn⟩

/-- Finitely generated solvable bounded Engel groups are nilpotent.
Neither finiteness nor residual finiteness is required. -/
theorem solvable_nilpotent [Group.FG G] (law : Law k G) (sol : Group.IsSolvable G) :
    Group.IsNilpotent G := by
  obtain ⟨d,hd⟩ := sol.solvable
  clear sol
  induction d generalizing G with
  | zero => exact nilpotent_iff_lowerCentralSeries.mpr ⟨0,hd⟩
  | succ d ih =>
    let A := derivedSeries G d
    let q := QuotientGroup.mk' A
    have onto := QuotientGroup.mk'_surjective A
    have hq : derivedSeries (G ⧸ A) d = ⊥ := by
      rw [← map_derivedSeries_eq onto,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
    have nil := ih (push_law q onto law) hq
    obtain ⟨c,hc⟩ := nilpotent_iff_lowerCentralSeries.mp nil
    have lo : (⊤ : Subgroup G).lowerCentralSeries c ≤ A := by
      rw [← QuotientGroup.ker_mk' A,← Subgroup.map_eq_bot_iff,map_lowerCentralSeries,
        Subgroup.map_top,MonoidHom.range_eq_top.mpr onto]
      exact hc
    have ab : A ≤ centralizer (A : Set G) := commutator_eq_bot_iff_le_centralizer.mp hd
    obtain ⟨_,hi⟩ := action_layers law c A ab (lo.trans ab)
    exact central_layers lo hi

end Engel
