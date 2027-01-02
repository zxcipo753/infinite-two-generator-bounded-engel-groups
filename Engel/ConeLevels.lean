module

public import Engel.ConeGates

@[expose] public section

namespace Engel.Cone.Family
open Metric Real
variable {Y : Stage} {L R : ℝ} (P : Family Y L R)

noncomputable def lamp (i : P.Index) (p : P.upstairs.X) (s : ℝ) : Point (pieces P.δ P.F P.strong) R :=
  if h : 0 ≤ s ∧ s ≤ R then (point_at R (P.portal_mem i p) h.1 h.2).choose else .base (P.portal i p)

theorem lamp_coord (i : P.Index) (p : P.upstairs.X) (s : ℝ) (l : 0 ≤ s) (r : s ≤ R) :
    Coord i (P.portal i p) s (ρ := R) (P.lamp i p s) := by
  rw [lamp,dite_eq_left (And.intro l r)]
  exact (point_at R (P.portal_mem i p) l r).choose_spec

theorem at_level (i : P.Index) (p : P.upstairs.X) :
    Coord i (P.portal i p) (P.level i p) (ρ := R) (P.lamp i p (P.level i p)) :=
  P.lamp_coord i p _ (P.level_nn _ _) (P.level_top _ _)

theorem lamp_inside {i : P.Index} {p : P.upstairs.X} (h : P.level i p < R) :
    P.lamp i p (P.level i p) = p := by
  apply (P.at_level _ _).unique P.radius
  rw [← P.portal_eq h]
  exact P.shadow_inside h

theorem lamp_rim (i : P.Index) (p : P.upstairs.X) : P.lamp i p R = Point.base (P.portal i p) :=
  (P.lamp_coord _ _ _ (by linarith [P.radius]) le_rfl).unique P.radius (.rim (P.portal_mem _ _))

noncomputable def arcCost (i : P.Index) (p q : P.upstairs.X) (s t : ℝ) :=
  stepCost R i (P.portal i p) s (P.portal i q) t

theorem arcCost_comm (i : P.Index) (p q : P.upstairs.X) (s t : ℝ) :
    P.arcCost i p q s t = P.arcCost i q p t s := by
  rw [arcCost,arcCost,stepCost,stepCost,polar_symm,
    (pieces_laws P.strong i).symm _ (P.portal_mem _ _) _ (P.portal_mem _ _)]

theorem arcCost_same (i : P.Index) (p : P.upstairs.X) {s t : ℝ} (h : t ≤ s) :
    P.arcCost i p p s t = s-t := by
  rw [arcCost,stepCost,(pieces_laws P.strong i).refl _ (P.portal_mem _ _),angle,
    zero_div,min_eq_right pi_pos.le,polar_radial h]

noncomputable def fork (i : P.Index) (p q : P.upstairs.X) :=
  (P.level i p + P.level i q - P.arcCost i p q (P.level i p) (P.level i q))/2

theorem fork_symm (i : P.Index) (p q : P.upstairs.X) :
    P.fork i p q = P.fork i q p := by rw [fork,fork,arcCost_comm,add_comm]

theorem fork_bounds (i : P.Index) (p q : P.upstairs.X) :
    0 ≤ P.fork i p q ∧ P.fork i p q ≤ P.level i p := by
  have k := arc_triangle P.radius (pieces_laws P.strong i) (P.at_level i p)
    (Coord.tip (P.portal_mem i q)) (P.at_level i q)
  have l := P.level_nn i p
  have r := P.level_nn i q
  rw [stepCost,stepCost,stepCost,polar_zero l,polar_symm 0,polar_zero r] at k
  have d := (abs_le.mp (radial_lower l r
    (angle R (i.val.length (P.portal i p) (P.portal i q))))).1
  unfold fork arcCost stepCost
  constructor <;> linarith

noncomputable def radialSite (i : P.Index) (p : P.upstairs.X) (s : ℝ) (hs : 0 ≤ s) :
    PolarSite i := (⟨_,P.portal_mem i p⟩,⟨s,hs⟩)

theorem fork_link (i : P.Index) (p q v : P.upstairs.X) :
    min (P.fork i p v) (P.fork i q v) - 3 ≤ P.fork i p q :=
  at_apex P.radius i (pieces_laws P.strong i)
    (P.radialSite i p _ (P.level_nn _ _)) (P.radialSite i q _ (P.level_nn _ _))
    (P.radialSite i v _ (P.level_nn _ _))

end Engel.Cone.Family
