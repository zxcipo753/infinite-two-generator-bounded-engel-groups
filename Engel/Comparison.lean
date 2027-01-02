module

public import Engel.Intrinsic

@[expose] public section

namespace Engel.Cone
open Real

variable {X : Type} [MetricSpace X] {D ρ a u v : ℝ} {S : Set (Piece X D)} {x y : X}

theorem base_cost (hr : 1 ≤ ρ) (hu : 0 ≤ u) (h : cost ρ u < 2*ρ) :
    u ≤ π * sinh (cost ρ u/2) := by
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have hh := sinh_lt_sinh.mpr (show cost ρ u/2 < ρ by linarith)
  rw [formula] at hh ⊢
  have hm : u / sinh ρ ≤ π := by
    by_contra! e
    rw [min_eq_left e.le,sin_pi_div_two,mul_one] at hh
    exact lt_irrefl _ hh
  rw [min_eq_right hm]
  have he := mul_le_sin (show 0 ≤ u / sinh ρ / 2 by positivity) (by linarith)
  calc
    _ = π * (sinh ρ * (2/π * (u/sinh ρ/2))) := by field_simp
    _ ≤ _ := by gcongr

theorem expand_add (hu : 0 ≤ u) (hv : 0 ≤ v) :
    π * sinh (u/2) + π * sinh (v/2) ≤ π * sinh ((u+v)/2) := by
  rw [← mul_add,add_div,sinh_add]
  apply mul_le_mul_of_nonneg_left _ pi_pos.le
  exact add_le_add
    (le_mul_of_one_le_right (sinh_nonneg_iff.mpr (by positivity)) (one_le_cosh _))
    (le_mul_of_one_le_left (sinh_nonneg_iff.mpr (by positivity)) (one_le_cosh _))

theorem Chain.comparison (hr : 1 ≤ ρ) (h : Chain S ρ x y a) (ha : a < 2*ρ) :
    dist x y ≤ π * sinh (a/2) := by
  induction h with
  | start => simp
  | @base a z h y ih =>
    have hy : 0 ≤ dist z y := dist_nonneg
    have e : dist z y ≤ π * sinh (dist z y / 2) := by
      nlinarith [self_le_sinh_iff.mpr (show 0 ≤ dist z y / 2 by positivity),pi_gt_three]
    exact (dist_triangle x z y).trans ((add_le_add (ih (by linarith)) e).trans
      (expand_add (h.nonneg hr) hy))
  | @cone a z y h Y _ hz hy ih =>
    have hu := dist_nonneg.trans (Y.lower _ hz _ hy)
    have hv := cost_nonneg hr hu
    have e := (Y.lower _ hz _ hy).trans (base_cost hr hu (by linarith [h.nonneg hr]))
    exact (dist_triangle x z y).trans ((add_le_add (ih (by linarith)) e).trans
      (expand_add (h.nonneg hr) hv))

theorem dot_comparison (hr : 1 ≤ ρ) (h : dot S ρ x y < 2*ρ) :
    dist x y ≤ π * sinh (dot S ρ x y/2) := by
  let k := 2 * arsinh (dist x y / π)
  have e : min (2*ρ) k ≤ dot S ρ x y := by
    apply le_csInf ⟨_,Chain.base .start y⟩
    intro a ha
    rcases le_total (2*ρ) a with he|he
    · exact (min_le_left _ _).trans he
    by_cases ht : a < 2*ρ
    · have b := (Chain.comparison hr ha ht)
      rw [mul_comm π,← div_le_iff₀ pi_pos,← arsinh_le_arsinh,arsinh_sinh] at b
      exact (min_le_right _ _).trans (show k ≤ a by unfold k; linarith)
    exact (min_le_left _ _).trans (le_of_not_gt ht)
  have h' : k ≤ dot S ρ x y := (min_le_iff.mp e).resolve_left h.not_ge
  unfold k at h'
  rw [mul_comm π,← div_le_iff₀ pi_pos,← arsinh_le_arsinh,arsinh_sinh]
  linarith

/-- The base comparison in part (3) of Theorem 2.1. -/
theorem base_comparison (hr : 1 ≤ ρ) {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (lt : baseDistance ρ D F h x y < 2*ρ) :
    dist x y ≤ π * sinh (baseDistance ρ D F h x y / 2) := by
  unfold baseDistance at lt ⊢
  rw [glued_base hr (pieces_laws h)] at lt ⊢
  exact dot_comparison hr lt

theorem base_short (hr : 1 ≤ ρ) {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (x y : X) : baseDistance ρ D F h x y ≤ dist x y := by
  unfold baseDistance
  rw [glued_base hr (pieces_laws h)]
  simpa only [zero_add] using dot_le (S := pieces D F h) (o := x) (Chain.base .start y) hr

end Engel.Cone
