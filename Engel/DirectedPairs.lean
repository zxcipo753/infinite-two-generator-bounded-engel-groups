module

public import Engel.SelfNormalizing
public import Engel.GeometricReduction

@[expose] public section

namespace Engel.Stage
open Bounds Subgroup
variable {Y : Stage} {u : ℕ} {σ : NC.Size} {E B : Subgroup Y.G}
    {a b : Y.G} {x y l r : Y.X}

theorem Bridge.spectrum_gap (h : Y.Bridge u a b x y l r) (geo : Geometry Y) :
    3*pairError u < nominal u x y := by
  have t := (h.allowance geo).2.2
  have le : unitLength u ≤ L u := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  obtain ⟨i,j,_⟩ := pair_margins u
  unfold pairTest at i j
  linarith

variable (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
include geo ret cls

theorem pair_self_normalizing (he : E ∈ Y.pairsAt u) :
    normalizer (E : Set Y.G) = E := by
  obtain ⟨a,b,x,y,l,r,h,_,rfl⟩ := he
  have := h.kernel_finite geo ret
  rw [pairGroup,← h.pole_range geo ret]
  exact le_antisymm (fun _ ng => (h.poles geo ret).self_normalizing geo ret.history
    (h.normalizes geo ret cls) (h.largest_finite geo ret cls) (h.spectrum_gap geo) ng) le_normalizer

/-- The full normalizer statement gives an exact directed match:
the translated edge is itself in the original orbit of edges. -/
theorem pair_directed (he : E ∈ Y.pairsAt u) : Y.DirectedTest E := by
  have norm := pair_self_normalizing geo ret cls he
  obtain ⟨a,b,x,y,l,r,h,_,rfl⟩ := he
  refine ⟨x,W a b (m u-1) • x,pairTest u,?_,?_⟩
  · intro g move
    have small := h.endpoint_test geo ret cls 1 (one_mem _) g (by simpa only [one_smul] using move)
    apply (show Y.edgeKernel u a b l r ≤ Y.pairGroup u a b l r from le_sup_left)
    unfold edgeKernel
    generalize m u - 1 = n at small ⊢
    exact small
  intro g eq
  have mem : g ∈ Y.pairGroup u a b l r :=
    norm ▸ (show g ∈ normalizer (Y.pairGroup u a b l r : Set Y.G) from
      mem_normalizer_iff_map_conj_eq.mpr eq)
  have nn : 0 ≤ pairTest u := by linarith [(pair_margins u).1]
  exact ⟨g,mem,1,one_mem _,by rw [one_smul,dist_self]; exact nn,
    by rw [one_smul,dist_self]; exact nn⟩

theorem PairComparison.geometry (cmp : Y.PairComparison u) : Y.PairGeometry u :=
  ⟨cmp,fun _ he => pair_directed geo ret cls he.1⟩

theorem PairComparison.sharp_separation (cmp : Y.PairComparison u)
    (he : E ∈ Y.selected u) (hb : B ∈ Y.selected u) (ne : E ≠ B) :
    ¬ Y.LargeOverlap (10^8) (L u) (Y.orbitHull (10^8) E) (Y.orbitHull (10^8) B) := by
  have := geo.proper
  have := geo.discrete
  exact retained_separated geo.cover geo.segments geo.hyperbolic (by norm_num)
    (comparison_candidates geo ret cls cmp) he hb ne (selected_displacement ret geo cls)
    (fun _ h => pair_rows geo ret cls h.1) (by linarith [(row_room u).2])

theorem PairComparison.full_stabilizer (cmp : Y.PairComparison u)
    (he : E ∈ Y.selected u) (g : Y.G) :
    (g • ·) '' Y.orbitHull (10^8) E = Y.orbitHull (10^8) E ↔ g ∈ E :=
  selected_stabilizer (comparison_candidates geo ret cls cmp) geo
    (cmp.geometry geo ret cls).directed he g

end Engel.Stage
