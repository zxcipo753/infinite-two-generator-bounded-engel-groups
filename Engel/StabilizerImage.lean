module

public import Engel.LocalModels

@[expose] public section

namespace Engel.ConeAction
open Subgroup QuotientGroup NC
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

/-- Every downstairs stabilizer element lifts to an element fixing
the chosen vertex. The lift may require a deck transformation. -/
theorem stabilizer_image (v : A.nodes) :
    (A.groupAt v).map f = MulAction.stabilizer Z.G v.val := by
  have eq := (A.vertex_spec v).2
  ext g
  constructor
  · rintro ⟨u,hu,rfl⟩
    change f u • v.val = v.val
    rw [← eq,← A.equiv,show u • A.vertex v = A.vertex v from hu]
  intro hg
  obtain ⟨u,rfl⟩ := A.epi g
  obtain ⟨k,hk,h⟩ := A.fibers (u • A.vertex v) (A.vertex v)
    (by rw [A.equiv,eq]; exact hg)
  exact ⟨k*u,show (k*u) • A.vertex v = A.vertex v by rw [mul_smul,h],
    by rw [map_mul,hk,one_mul]⟩

theorem stabilizer_quotient (v : A.nodes) (N : Subgroup (A.groupAt v)) [N.Normal]
    (inter : f.ker.comap (A.groupAt v).subtype = N) :
    ∃ e : (A.groupAt v ⧸ N) ≃* MulAction.stabilizer Z.G v.val,
      ∀ x : A.groupAt v, (e (QuotientGroup.mk x)).val = f x.val := by
  let q := f.subgroupMap (A.groupAt v)
  have eq : N = q.ker := by
    rw [← inter]
    ext x
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (show q x = 1 from h)⟩
  let e := quotientKerEquivOfSurjective q (f.subgroupMap_surjective _)
  exact ⟨((quotientMulEquivOfEq eq).trans e).trans (MulEquiv.subgroupCongr
    (A.stabilizer_image v)),fun _ => rfl⟩

/-- Only the upstairs stabilizer and the kernel intersection are needed
to identify the entire local quotient square. -/
theorem match_of_kernel (v : A.nodes) {E Q : Type} [Group E] [Group Q]
    (π : E →* Q) (onto : Function.Surjective π)
    (i : E →* Y.G) (inj : Function.Injective i) (range_eq : i.range = A.groupAt v)
    (inter : f.ker.comap i = π.ker) : ∃ m : A.MatchAt v π, m.inc = i := by
  let P := MulAction.stabilizer Z.G v.val
  have mem (x : E) : f (i x) ∈ P := by
    unfold P
    rw [← A.stabilizer_image,← range_eq]
    exact mem_map_of_mem _ ⟨x,rfl⟩
  let q : E →* P := (f.comp i).codRestrict P mem
  have surj : Function.Surjective q := by
    intro u
    have hu : u.val ∈ (A.groupAt v).map f := (SetLike.ext_iff.mp (A.stabilizer_image v) _).mpr u.property
    rw [← range_eq] at hu
    obtain ⟨_,⟨x,rfl⟩,hx⟩ := hu
    exact ⟨x,Subtype.ext hx⟩
  have eq : π.ker = q.ker := by
    rw [← inter]
    ext x
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val (show q x = 1 from h)⟩
  let e := quotientKerEquivOfSurjective π onto
  let d := (quotientMulEquivOfEq eq).trans (quotientKerEquivOfSurjective q surj)
  refine ⟨⟨i,inj,range_eq,e.symm.trans d,?_⟩,rfl⟩
  intro x
  change f (i x) = (d (e.symm (e (QuotientGroup.mk x)))).val
  rw [e.symm_apply_apply]
  rfl

theorem model_of_kernel (v : A.nodes) (r : Size) {K : Type} [Group K] [Finite K]
    (α : Cp r →* MulAut K)
    (up : (∃ i : AxialE r α →* Y.G, Function.Injective i ∧ i.range = A.groupAt v ∧
      f.ker.comap i = (axialMap r α).ker) ∨
      ∃ i : PairE r α →* Y.G, Function.Injective i ∧ i.range = A.groupAt v ∧
      f.ker.comap i = (pairMap r α).ker) : A.Model v r := by
  refine ⟨K,inferInstance,inferInstance,α,?_⟩
  rcases up with ⟨i,hi,im,eq⟩|⟨i,hi,im,eq⟩
  · obtain ⟨m,_⟩ := A.match_of_kernel v _ (axial_onto r α) i hi im eq
    exact Or.inl ⟨m⟩
  obtain ⟨m,_⟩ := A.match_of_kernel v _ (pair_onto r α) i hi im eq
  exact Or.inr ⟨m⟩

end Engel.ConeAction
