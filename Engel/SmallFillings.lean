module

public import Engel.OrdinaryFamily

@[expose] public section

namespace Engel.PositiveStage
open Bounds Stage Cone
variable {σ : NC.Size} {u : ℕ} (T : PositiveStage u (blocks u) σ)

/-- Build the inputs of the cone theorem, including the metric scale,
closed pieces, intrinsic compact domains, and the local model kernels. -/
theorem selected_family (cls : σ.c = c u) (hp : P u < σ.p) (rounding : Real.sinh (10^35) ≤ (u:ℝ))
    (p : T.Y.PairGeometry u) (d : Scales) (ell : d.ell = unitLength u) (count : d.m = m u) :
    ∃ C : Family T.Y (invEps u) (10^35), C.Small ∧ C.Ordinary d σ := by
  have := T.geom.proper
  have := T.geom.discrete
  let hl := Layout.positive u
  let Z := T.Y.scaled hl
  let : MulAction T.Y.G Z.X := Z.act
  have : ProperSpace Z.X := (scale_proper hl T.geom.cover).1
  let A : Layout T.Y Z u σ := ⟨T.geom,pair_data T.retained,cls,p,T.Y.toScaled hl,
    scaled_distance hl,fun _ _ => rfl⟩
  exact A.ordinary_family (scale_segments hl T.geom.segments)
    (scale_hyperbolic hl T.geom.hyperbolic) cls hp rounding d ell count

end Engel.PositiveStage

namespace Engel.Cone

/-- Remaining global metric assertion at the numerical radius.
The statement concerns the cone space before taking any quotient. -/
def SmallUpstairs : Prop :=
  ∀ (Y : Stage) (L : ℝ) (C : Family Y L (10^35)), Geometry Y → C.Small →
    Hyperbolic C.upstairs.X (10^5)

theorem SmallUpstairs.realization (up : SmallUpstairs) {Y : Stage} {L : ℝ}
    (C : Family Y L (10^35)) (geo : Geometry Y) (h : C.Small) (eqv : C.Equivariant) :
    ∃ R : C.Realization, Hyperbolic R.Z.X 15100000 ∧
      ∀ p : C.V, ∀ t, (∀ W, t ≤ glued p (.apex W)) →
        ∀ g ∈ C.J, g ≠ 1 → min (2*t) (10^35/5) ≤ glued p (rotate C.strong C.inv g p) := by
  have r := C.cone_quotient geo eqv (D := 10^5) (by norm_num) (by norm_num)
    (by norm_num) (up _ _ C geo h)
  rwa [show (151:ℝ)*10^5 = 15100000 by norm_num] at r

end Engel.Cone

namespace Engel.Bounds
open Cone

def ActiveComparisons : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p →
    ∀ T : PositiveStage F (blocks F) r, T.Y.Active scales → T.Y.PairGeometry F

/-- No selected family, kernel identification, compactness, lifting,
or data from the next action occur among these hypotheses. -/
theorem active_of_comparisons (up : SmallUpstairs) (cmp : ActiveComparisons) : ActiveFillings := by
  intro r cls hp T active
  obtain ⟨C,small,o⟩ := T.selected_family cls hp rounded_scale (cmp r cls hp T active) scales rfl rfl
  exact Family.equivariant_filling T.geom (up _ _ C T.geom small) o

theorem sequence_of_comparisons (up : SmallUpstairs) (cmp : ActiveComparisons)
    (S : Start F (blocks F)) (p : ℕ) (hp : p.Prime) (large : P F < p) :
    ∃ s : MarkedSequence scales p (blocks F), s.Later :=
  local_sequence S (active_of_comparisons up cmp) p hp large

end Engel.Bounds
