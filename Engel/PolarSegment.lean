module

public import Engel.Polar

@[expose] public section

namespace Engel.Cone
open Real

/-- Resolve a positive linear combination of the two unit directions.
The zero vector is allowed when the angle is π. -/
theorem resolve_angle {θ a b R : ℝ} (lo : 0 ≤ θ) (hi : θ ≤ π)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ R)
    (sq : R^2 = (a+b*cos θ)^2 + (b*sin θ)^2) :
    ∃ α, 0 ≤ α ∧ α ≤ θ ∧ R*cos α = a+b*cos θ ∧ R*cos (θ-α) = b+a*cos θ := by
  have sq' : R^2 = (b+a*cos θ)^2 + (a*sin θ)^2 := by
    linear_combination sq + (b^2-a^2) * sin_sq_add_cos_sq θ
  have x := le_of_sq_le_sq (show (a+b*cos θ)^2 ≤ R^2 by
    linarith [sq_nonneg (b*sin θ)]) hr
  have y := le_of_sq_le_sq (show (b+a*cos θ)^2 ≤ R^2 by
    linarith [sq_nonneg (a*sin θ)]) hr
  rcases hr.eq_or_lt with z|pos
  · subst R
    have zl : a+b*cos θ = 0 := by nlinarith [sq_nonneg (b*sin θ)]
    have zr : b+a*cos θ = 0 := by nlinarith [sq_nonneg (a*sin θ)]
    exact ⟨0,le_rfl,lo,by rw [zero_mul,zl],by rw [zero_mul,zr]⟩
  let α := arccos ((a+b*cos θ)/R)
  have lower : -R ≤ a+b*cos θ := by
    have := le_of_sq_le_sq (show (-(a+b*cos θ))^2 ≤ R^2 by
      rw [neg_sq]; linarith [sq_nonneg (b*sin θ)]) hr
    linarith
  have cs : R*cos α = a+b*cos θ := by
    rw [show α = _ from rfl,cos_arccos ((le_div_iff₀ pos).mpr (by linarith))
      ((div_le_iff₀ pos).mpr (by linarith)),mul_div_cancel₀ _ pos.ne']
  have ls : 0 ≤ α := arccos_nonneg _
  have hs : α ≤ π := arccos_le_pi _
  have ss : R*sin α = b*sin θ := by
    have eq : (R*sin α)^2 = (b*sin θ)^2 := by
      rw [← cs] at sq
      linear_combination sq + R^2 * sin_sq_add_cos_sq α
    exact (sq_eq_sq₀ (mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi ls hs))
      (mul_nonneg hb (sin_nonneg_of_nonneg_of_le_pi lo hi))).mp eq
  have cmp : cos θ * R ≤ a+b*cos θ := by
    rcases le_total 0 (cos θ) with h|h
    · have tot : R ≤ a+b := by
        apply le_of_sq_le_sq _ (add_nonneg ha hb)
        have s : R^2 = a^2+b^2+2*a*b*cos θ := by
          linear_combination sq + b^2 * sin_sq_add_cos_sq θ
        linarith [mul_le_mul_of_nonneg_left (cos_le_one θ) (show 0 ≤ 2*a*b by positivity)]
      linarith [mul_le_mul_of_nonneg_left tot h,
        mul_le_mul_of_nonneg_right (cos_le_one θ) ha]
    have e := mul_le_mul_of_nonpos_left y h
    have k : a*cos θ^2 ≤ a := by
      nlinarith only [mul_nonneg ha (sq_nonneg (sin θ)),
        congrArg (a * ·) (sin_sq_add_cos_sq θ)]
    linarith
  refine ⟨α,ls,?_,cs,?_⟩
  · simpa only [arccos_cos lo hi] using arccos_le_arccos ((le_div_iff₀ pos).mpr cmp)
  rw [cos_sub]
  linear_combination cos θ * cs + sin θ * ss + b * sin_sq_add_cos_sq θ

/-- Hyperboloid interpolation weights for a point at distance s. -/
theorem polar_weights {d s : ℝ} (hd : 0 < d) (lo : 0 ≤ s) (hi : s ≤ d) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ a+b*cosh d = cosh s ∧ b+a*cosh d = cosh (d-s) ∧
      a*cosh s+b*cosh (d-s) = 1 := by
  have h := sinh_pos_iff.mpr hd
  refine ⟨sinh (d-s)/sinh d,sinh s/sinh d,
    div_nonneg (sinh_nonneg_iff.mpr (sub_nonneg.mpr hi)) h.le,
    div_nonneg (sinh_nonneg_iff.mpr lo) h.le,?_,?_,?_⟩
  · rw [sinh_sub]
    field_simp
    ring
  · rw [sinh_sub,cosh_sub]
    field_simp
    linear_combination -sinh s * cosh_sq_sub_sinh_sq d
  · field_simp
    rw [mul_comm (sinh s),← sinh_add,sub_add_cancel]

/-- A geodesic chord of the model sector stays inside the radial cap. -/
theorem polar_interpolate {r t θ s ρ : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hr' : r ≤ ρ) (ht' : t ≤ ρ) (lo : 0 ≤ θ) (hi : θ ≤ π)
    (hs : 0 ≤ s) (h : s ≤ polar r t θ) :
    ∃ u α, 0 ≤ u ∧ u ≤ ρ ∧ 0 ≤ α ∧ α ≤ θ ∧
      polar r u α = s ∧ polar u t (θ-α) = polar r t θ - s := by
  let d := polar r t θ
  by_cases z : s = 0
  · subst s
    exact ⟨r,0,hr,hr',le_rfl,lo,by rw [polar_radial le_rfl,sub_self],by simp⟩
  obtain ⟨a,b,ha,hb,e,f,g⟩ := polar_weights ((lt_of_le_of_ne hs (Ne.symm z)).trans_le h) hs h
  let C := a*cosh r + b*cosh t
  let P := a*sinh r
  let Q := b*sinh t
  have hc : 0 ≤ C := add_nonneg (mul_nonneg ha (cosh_pos _).le) (mul_nonneg hb (cosh_pos _).le)
  have d₀ := polar_law hr ht θ
  have d₁ : C*cosh r - sinh r*(P+Q*cos θ) = cosh s := by
    unfold C P Q
    linear_combination e + a * cosh_sq_sub_sinh_sq r - b * d₀
  have d₂ : C*cosh t - sinh t*(Q+P*cos θ) = cosh (d-s) := by
    unfold C P Q d
    linear_combination f + b * cosh_sq_sub_sinh_sq t - a * d₀
  have hyper : C^2 = 1 + (P+Q*cos θ)^2 + (Q*sin θ)^2 := by
    unfold C P Q
    unfold C P Q at d₁ d₂
    linear_combination g + a * d₁ + b * d₂ - (b*sinh t)^2 * sin_sq_add_cos_sq θ
  have hc' : 1 ≤ C := by nlinarith only [hc,hyper,sq_nonneg (P+Q*cos θ),sq_nonneg (Q*sin θ)]
  let u := arcosh C
  have up : 0 ≤ u := arcosh_nonneg hc'
  have eu : cosh u = C := cosh_arcosh hc'
  have eq : (sinh u)^2 = (P+Q*cos θ)^2 + (Q*sin θ)^2 := by
    rw [← eu] at hyper
    linear_combination hyper - cosh_sq_sub_sinh_sq u
  obtain ⟨α,hα,hα',p,q⟩ := resolve_angle lo hi
    (show 0 ≤ P from mul_nonneg ha (sinh_nonneg_iff.mpr hr))
    (show 0 ≤ Q from mul_nonneg hb (sinh_nonneg_iff.mpr ht)) (sinh_nonneg_iff.mpr up) eq
  refine ⟨u,α,up,?_,hα,hα',?_,?_⟩
  · have ab : a+b ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left (one_le_cosh s) ha,
        mul_le_mul_of_nonneg_left (one_le_cosh (d-s)) hb]
    have hp := hr.trans hr'
    have mono {w : ℝ} (hw : 0 ≤ w) (le : w ≤ ρ) : cosh w ≤ cosh ρ :=
      cosh_le_cosh.mpr (by rwa [abs_of_nonneg hw,abs_of_nonneg hp])
    have k : cosh u ≤ cosh ρ := by
      rw [eu]
      unfold C
      linarith [mul_le_mul_of_nonneg_left (mono hr hr') ha,
        mul_le_mul_of_nonneg_left (mono ht ht') hb,
        mul_le_mul_of_nonneg_right ab (cosh_pos ρ).le]
    simpa only [abs_of_nonneg up,abs_of_nonneg hp] using cosh_le_cosh.mp k
  · rw [polar,eu,mul_assoc (sinh r),p,mul_comm (cosh r),d₁,arcosh_cosh hs]
  rw [polar_symm u t,polar,eu,mul_assoc (sinh t),q,mul_comm (cosh t),d₂,
    arcosh_cosh (sub_nonneg.mpr h)]

end Engel.Cone
