module

public import Engel.ConeLevels

@[expose] public section

namespace Engel.Cone.Family
open Metric Real
variable {Y : Stage} {L R : ℝ} (P : Family Y L R)

theorem junction (i : P.Index) (p q : P.upstairs.X) (t : ℝ) (l : 0 ≤ t)
    (h : t ≤ P.fork i p q) : glued (P.lamp i p t) (P.lamp i q t) ≤ 12 := by
  have a := h.trans (P.fork_bounds _ _ _).2
  have b : t ≤ P.level i q := h.trans (by rw [P.fork_symm]; exact (P.fork_bounds _ _ _).2)
  have r := a.trans (P.level_top i p)
  have e : min ((P.level i p+t-P.arcCost i p p (P.level i p) t)/2)
      (P.fork i q p) - 3 ≤ (t+P.level i q-P.arcCost i p q t (P.level i q))/2 := by
    have m := at_apex P.radius i (pieces_laws P.strong i)
      (P.radialSite i p t l) (P.radialSite i q _ (P.level_nn i q))
      (P.radialSite i p _ (P.level_nn i p))
    rw [add_comm (P.level i p),P.arcCost_comm i p p]
    exact m
  rw [P.arcCost_same i p a,P.fork_symm i q p,min_eq_left (by linarith)] at e
  have f : min ((t+P.level i q-P.arcCost i p q t (P.level i q))/2)
      ((t+P.level i q-P.arcCost i q q t (P.level i q))/2) - 3 ≤
      (t+t-P.arcCost i p q t t)/2 :=
    at_apex P.radius i (pieces_laws P.strong i)
      (P.radialSite i p t l) (P.radialSite i q t l) (P.radialSite i q _ (P.level_nn i q))
  rw [P.arcCost_comm i q q,P.arcCost_same i q b,sub_le_iff_le_add,min_le_iff] at f
  have k := (Walk.arc .start (P.lamp_coord i p t l r) (P.lamp_coord i q t l r)).upper P.radius
  rw [zero_add] at k
  apply k.trans
  change P.arcCost i p q t t ≤ 12
  rcases f with f|f <;> linarith

theorem rim_cost (i : P.Index) (p q : P.upstairs.X) :
    P.arcCost i p q R R ≤ dist (P.portal i p) (P.portal i q) + 8*P.δ := by
  have hr := P.radius
  have r : 0 ≤ R := by linarith
  have a := P.portal_mem i p
  have b := P.portal_mem i q
  apply le_trans _ (i.val.upper _ a _ b)
  have u := dist_nonneg.trans (i.val.lower _ a _ b)
  have k := inner_upper hr r u
  rw [← cone_formula hr (Coord.rim a) (Coord.rim b)] at k
  have nn : 0 ≤ stepCost R i (P.portal i p) R (P.portal i q) R := polar_pos r r _
  have s := self_le_sinh_iff.mpr (div_nonneg nn (by norm_num : (0:ℝ) ≤ 2))
  have pos := sinh_pos_iff.mpr (by linarith : 0 < R)
  apply le_of_mul_le_mul_left _ pos
  unfold arcCost
  linarith [mul_le_mul_of_nonneg_left s pos.le]

theorem near_fork (i : P.Index) (p q : P.upstairs.X)
    (a : R-1 ≤ P.level i p) (b : R-1 ≤ P.level i q)
    (l : dist (P.portal i p) (P.portal i q) ≤ 3) : R-6 ≤ P.fork i p q := by
  have k : P.arcCost i p q (P.level i p) (P.level i q) ≤
      P.arcCost i p p (P.level i p) R + P.arcCost i p q R (P.level i q) :=
    arc_triangle P.radius (pieces_laws P.strong i) (P.at_level i p)
      (.rim (P.portal_mem i p)) (P.at_level i q)
  have t : P.arcCost i p q R (P.level i q) ≤
      P.arcCost i p q R R + P.arcCost i q q R (P.level i q) :=
    arc_triangle P.radius (pieces_laws P.strong i) (.rim (P.portal_mem i p))
      (.rim (P.portal_mem i q)) (P.at_level i q)
  rw [P.arcCost_comm i p p,P.arcCost_same i p (P.level_top i p)] at k
  rw [P.arcCost_same i q (P.level_top i q)] at t
  unfold fork
  linarith [P.small,P.rim_cost i p q]

end Engel.Cone.Family
