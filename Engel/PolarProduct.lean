module

public import Engel.Radial
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Engel.Cone
open Real

variable {r t s A B C : ℝ}

/-- Twice the hyperbolic cosine as a convex combination. -/
theorem polar_split (hr : 0 ≤ r) (ht : 0 ≤ t) (A : ℝ) :
    2*cosh (polar r t A) =
      cos (A/2)^2 * (exp (r-t)+exp (t-r)) +
      sin (A/2)^2 * (exp (r+t)+exp (-(r+t))) := by
  have h : cos A = cos (A/2)^2 - sin (A/2)^2 := by
    rw [← cos_two_mul',mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
  have eq : exp (r-t)+exp (t-r) = 2*(cosh r*cosh t-sinh r*sinh t) := by
    rw [← cosh_sub,cosh_eq,neg_sub]; ring
  have eq' : exp (r+t)+exp (-(r+t)) = 2*(cosh r*cosh t+sinh r*sinh t) := by
    rw [← cosh_add,cosh_eq]; ring
  rw [polar_law hr ht,h,eq,eq']
  linear_combination -2*cosh r*cosh t * sin_sq_add_cos_sq (A/2)

noncomputable def visual (r t A : ℝ) := exp (polar r t A - (r+t))

theorem visual_lower (hr : 0 ≤ r) (ht : 0 ≤ t) (A : ℝ) :
    exp (-2*r) ≤ visual r t A ∧ exp (-2*t) ≤ visual r t A ∧
    sin (A/2)^2 ≤ 2*visual r t A := by
  have b := abs_le.mp (radial_lower hr ht A)
  unfold visual
  refine ⟨exp_le_exp.mpr (by linarith [b.1]),exp_le_exp.mpr (by linarith [b.2]),?_⟩
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  have h := polar_split hr ht A
  rw [cosh_eq] at h
  have m : exp (-polar r t A) ≤ exp (polar r t A) :=
    exp_le_exp.mpr (by linarith [polar_pos hr ht A])
  linarith [show 0 ≤ cos (A/2)^2 * (exp (r-t)+exp (t-r)) by positivity,
    show 0 ≤ sin (A/2)^2 * exp (-(r+t)) by positivity]

theorem visual_upper (hr : 0 ≤ r) (ht : 0 ≤ t) (A : ℝ) :
    visual r t A ≤ exp (-2*r)+exp (-2*t)+2*sin (A/2)^2 := by
  unfold visual
  rw [exp_sub,div_le_iff₀ (exp_pos _),add_mul,add_mul,← exp_add,← exp_add,
    show -2*r+(r+t) = t-r by ring,show -2*t+(r+t) = r-t by ring]
  have h := polar_split hr ht A
  rw [cosh_eq] at h
  have a := mul_le_mul_of_nonneg_right
    (show cos (A/2)^2 ≤ 1 by linarith [sin_sq_add_cos_sq (A/2),sq_nonneg (sin (A/2))])
    (show 0 ≤ exp (r-t)+exp (t-r) by positivity)
  have b := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show -(r+t) ≤ r+t by linarith))
    (sq_nonneg (sin (A/2)))
  linarith [exp_pos (-polar r t A)]

theorem half_angle (lo : 0 ≤ A) (hi : A ≤ π) : A/4 ≤ sin (A/2) := by
  have le := mul_le_sin (show 0 ≤ A/2 by linarith) (by linarith)
  have h : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ A/2 by linarith)]

theorem visual_three (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ha : 0 ≤ A) (ha' : A ≤ π) (hb : 0 ≤ B) (hb' : B ≤ π)
    (hc : 0 ≤ C) (hc' : C ≤ π) (tri : C ≤ A+B) :
    visual r t C ≤ 33*(visual r s A + visual t s B) := by
  have le : sin (C/2) ≤ 2*(sin (A/2)+sin (B/2)) := by
    linarith [half_angle ha ha',half_angle hb hb',sin_le (show 0 ≤ C/2 by linarith)]
  have sq := pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi
    (by linarith : 0 ≤ C/2) (by linarith)) le 2
  have a := visual_lower hr hs A
  have b := visual_lower ht hs B
  linarith [visual_upper hr ht C,a.1,b.1,a.2.2,b.2.2,sq_nonneg (sin (A/2)-sin (B/2))]

theorem polar_product (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (ha : 0 ≤ A) (ha' : A ≤ π) (hb : 0 ≤ B) (hb' : B ≤ π)
    (hc : 0 ≤ C) (hc' : C ≤ π) (tri : C ≤ A+B) :
    min ((r+s-polar r s A)/2) ((t+s-polar t s B)/2) - 3 ≤ (r+t-polar r t C)/2 := by
  have e : 66 ≤ exp 6 := by
    have v := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2)
      (show 5/2 ≤ exp 1 by linarith [exp_one_gt_d9]) 6
    rw [show (6:ℝ) = 1+1+1+1+1+1 by norm_num,exp_add,exp_add,exp_add,exp_add,exp_add]
    linarith
  let m := min ((r+s-polar r s A)/2) ((t+s-polar t s B)/2)
  have a : visual r s A ≤ exp (-2*m) := exp_le_exp.mpr (by
    have h : m ≤ (r+s-polar r s A)/2 := min_le_left _ _
    linarith)
  have b : visual t s B ≤ exp (-2*m) := exp_le_exp.mpr (by
    have h : m ≤ (t+s-polar t s B)/2 := min_le_right _ _
    linarith)
  have le : visual r t C ≤ exp (6+ -2*m) := by
    rw [exp_add]
    linarith [visual_three hr ht hs ha ha' hb hb' hc hc' tri,
      mul_le_mul_of_nonneg_right e (exp_pos (-2*m)).le]
  change m - 3 ≤ _
  unfold visual at le
  linarith [exp_le_exp.mp le]

end Engel.Cone
