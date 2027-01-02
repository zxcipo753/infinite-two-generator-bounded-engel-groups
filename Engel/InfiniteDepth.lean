module

public import Engel.CommonCentralizer

@[expose] public section

namespace Engel.Local
open Quadratic
variable {p : ℕ} [Fact p.Prime] {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] [Algebra (ZMod p) 𝕜]
  {L : Type} [LieRing L] [LieAlgebra 𝕜 L]

theorem Critical.impossible {a : Bool → L} (h : Critical 𝕜 p a) (big : 5 < p) : False := by
  have := h.nontrivial
  let : LieAlgebra (ZMod p) L :=
    { Module.compHom L (algebraMap (ZMod p) 𝕜) with
      lie_smul := fun t x y => lie_smul (algebraMap (ZMod p) 𝕜 t) x y }
  obtain ⟨S,f,⟨s,m,ne⟩,sand⟩ := flexible_sandwiches 𝕜 big h.nil
  have k := active_span (p := p) (by omega) f sand
  obtain ⟨T,t,le,d⟩ := h.detects f.ideal (Submodule.subset_span m) ne
  obtain ⟨v,nz,r⟩ := k T t le
  exact nz (d v r)

theorem finite_depth (big : 5 < p)
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0)
    {a : Bool → L} (gen : Generates 𝕜 a) : ∃ n, ∀ s ∈ line a n, s = 0 := by
  by_contra bad
  have surv : survives a (⊥ : LieIdeal 𝕜 L) := fun n sub =>
    bad ⟨n,fun x hx => (LieSubmodule.mem_bot _).mp (sub hx)⟩
  obtain ⟨I,m⟩ := maximal_survives surv
  exact (critical_image gen nil m).impossible big

include 𝕜 in
theorem infinite_depth (big : 5 < p)
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0) (a : Bool → L) :
    ∃ n, ∀ s ∈ line a n, s = 0 := by
  let K := LieSubalgebra.lieSpan 𝕜 L (Set.range a)
  let b : Bool → K := fun i => ⟨a i,LieSubalgebra.subset_lieSpan ⟨i,rfl⟩⟩
  have gen : Generates 𝕜 b := by
    intro U m x
    have le : K ≤ U.map K.incl :=
      LieSubalgebra.lieSpan_le.mpr (by rintro _ ⟨i,rfl⟩; exact ⟨_,m i,rfl⟩)
    obtain ⟨z,h,e⟩ := le x.property
    exact (show z = x from Subtype.ext e) ▸ h
  have knil (x y : K) : (fun v => ⁅x,v⁆)^[p-1] y = 0 :=
    Subtype.ext ((map_iterate K.incl x y _).trans (nil _ _))
  obtain ⟨n,h⟩ := finite_depth big knil gen
  refine ⟨n,?_⟩
  change ∀ s ∈ line (K.incl ∘ b) n, s = 0
  rw [image_line]
  rintro _ ⟨x,m,rfl⟩
  rw [h x m,map_zero]


end Engel.Local
