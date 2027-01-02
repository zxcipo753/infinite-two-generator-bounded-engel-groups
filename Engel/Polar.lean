module

public import Engel.Cone
public import Mathlib.Analysis.SpecialFunctions.Arcosh

@[expose] public section

/-! The hyperbolic law of cosines, including the triangle inequality for
the capped angular metric. Move the middle point to the origin and
apply the two-dimensional Cauchy inequality to the spatial coordinates. -/
namespace Engel.Cone
open Real

noncomputable def polar (r t θ : ℝ) :=
  arcosh (cosh r * cosh t - sinh r * sinh t * cos θ)

variable {r t s A B C ρ u v w : ℝ}

theorem polar_arg (hr : 0 ≤ r) (ht : 0 ≤ t) (θ : ℝ) :
    1 ≤ cosh r * cosh t - sinh r * sinh t * cos θ := by
  have h := mul_le_mul_of_nonneg_left (cos_le_one θ)
    (mul_nonneg (sinh_nonneg_iff.mpr hr) (sinh_nonneg_iff.mpr ht))
  have e := one_le_cosh (r-t)
  rw [cosh_sub] at e
  linarith

theorem polar_law (hr : 0 ≤ r) (ht : 0 ≤ t) (θ : ℝ) :
    cosh (polar r t θ) = cosh r * cosh t - sinh r * sinh t * cos θ :=
  cosh_arcosh (polar_arg hr ht θ)

theorem polar_pos (hr : 0 ≤ r) (ht : 0 ≤ t) (θ : ℝ) :
    0 ≤ polar r t θ := arcosh_nonneg (polar_arg hr ht θ)

theorem polar_symm (r t θ : ℝ) : polar r t θ = polar t r θ := by
  unfold polar
  rw [mul_comm (cosh r),mul_comm (sinh r)]

theorem polar_mono (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : 0 ≤ A) (hb : B ≤ π)
    (hab : A ≤ B) : polar r t A ≤ polar r t B := by
  apply (arcosh_le_arcosh (zero_lt_one.trans_le (polar_arg hr ht A))
    (zero_lt_one.trans_le (polar_arg hr ht B))).mpr
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi ha hb hab)
    (mul_nonneg (sinh_nonneg_iff.mpr hr) (sinh_nonneg_iff.mpr ht))) _

theorem spatial (hr : 0 ≤ r) (ht : 0 ≤ t) (θ : ℝ) :
    sinh (polar r t θ)^2 =
      (sinh r * cosh t * cos θ - cosh r * sinh t)^2 + (sinh r * sin θ)^2 := by
  have h := cosh_sq_sub_sinh_sq (polar r t θ)
  rw [polar_law hr ht] at h
  linear_combination -h +
    (cosh r ^ 2 - sinh r ^ 2 * cos θ ^ 2) * cosh_sq_sub_sinh_sq t +
    cosh_sq_sub_sinh_sq r - sinh r ^ 2 * sin_sq_add_cos_sq θ

theorem cauchy_plane (a b c d x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ex : x^2 = a^2 + b^2) (ey : y^2 = c^2 + d^2) : b*d-a*c ≤ x*y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [mul_pow,ex,ey]
  nlinarith only [sq_nonneg (a*d + b*c)]

theorem polar_add (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s) (A B : ℝ) :
    polar r s (A+B) ≤ polar r t A + polar t s B := by
  rw [polar_symm t s]
  have h := cauchy_plane _ _ _ _ _ _ (sinh_nonneg_iff.mpr (polar_pos hr ht A))
    (sinh_nonneg_iff.mpr (polar_pos hs ht B)) (spatial hr ht A) (spatial hs ht B)
  have e : cosh (polar r s (A+B)) ≤ cosh (polar r t A + polar s t B) := by
    rw [cosh_add,polar_law hr hs,polar_law hr ht,polar_law hs ht,cos_add]
    linear_combination h -
      (cosh r * cosh s - sinh r * sinh s * cos A * cos B) * cosh_sq_sub_sinh_sq t
  rw [cosh_le_cosh, abs_of_nonneg (polar_pos hr hs _),
    abs_of_nonneg (add_nonneg (polar_pos hr ht _) (polar_pos hs ht _))] at e
  exact e

theorem polar_triangle (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ha' : A ≤ π) (hb' : B ≤ π)
    (hc : 0 ≤ C) (hc' : C ≤ π) (h : C ≤ A+B) :
    polar r s C ≤ polar r t A + polar t s B := by
  rcases le_total (A+B) π with h₁|h₁
  · exact (polar_mono hr hs hc h₁ h).trans (polar_add hr ht hs A B)
  have e := polar_add hr ht hs A (π-A)
  rw [add_sub_cancel] at e
  exact (polar_mono hr hs hc le_rfl hc').trans
    (e.trans (add_le_add_right (polar_mono ht hs (by linarith) hb' (by linarith)) _))

noncomputable def angle (ρ u : ℝ) := min π (u / sinh ρ)

theorem angle_nonneg (hr : 1 ≤ ρ) (hu : 0 ≤ u) : 0 ≤ angle ρ u := by
  have := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  unfold angle
  positivity

theorem angle_triangle (hr : 1 ≤ ρ) (hu : 0 ≤ u) (hv : 0 ≤ v) (h : w ≤ u+v) :
    angle ρ w ≤ angle ρ u + angle ρ v := by
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have e := div_le_div_of_nonneg_right h hs.le
  rw [add_div] at e
  have a := angle_nonneg hr hu
  have b := angle_nonneg hr hv
  unfold angle at *
  rcases le_total π (u / sinh ρ) with h₁|h₁
  · rw [min_eq_left h₁]; linarith [min_le_left π (w / sinh ρ)]
  rcases le_total π (v / sinh ρ) with h₂|h₂
  · rw [min_eq_left h₂]; linarith [min_le_left π (w / sinh ρ)]
  rw [min_eq_right h₁,min_eq_right h₂]
  exact (min_le_right _ _).trans e

theorem polar_equal (hr : 1 ≤ ρ) (hu : 0 ≤ u) :
    polar ρ ρ (angle ρ u) = cost ρ u := by
  have hp : 0 ≤ ρ := by linarith
  have he : cosh (cost ρ u) = cosh ρ * cosh ρ - sinh ρ * sinh ρ * cos (angle ρ u) := by
    let a := angle ρ u / 2
    have ea : cos (angle ρ u) = cos a ^ 2 - sin a ^ 2 := by
      rw [← cos_two_mul', show 2*a = angle ρ u by unfold a; ring]
    have ec : cosh (cost ρ u) = 2 * sinh (cost ρ u / 2)^2 + 1 := by
      have hh := cosh_add (cost ρ u / 2) (cost ρ u / 2)
      rw [add_halves] at hh
      nlinarith [cosh_sq (cost ρ u / 2)]
    rw [ec,formula,ea]
    change 2 * (sinh ρ * sin a)^2 + 1 = _
    linear_combination -cosh_sq_sub_sinh_sq ρ + sinh ρ ^ 2 * sin_sq_add_cos_sq a
  unfold polar
  rw [← he,arcosh_cosh (cost_nonneg hr hu)]

theorem polar_zero (hr : 0 ≤ r) (θ : ℝ) : polar r 0 θ = r := by
  simp [polar,arcosh_cosh hr]

theorem polar_radial (h : t ≤ r) : polar r t 0 = r - t := by
  rw [polar,cos_zero,mul_one,← cosh_sub,arcosh_cosh (sub_nonneg.mpr h)]

end Engel.Cone
