module

public import Engel.Cone

@[expose] public section

namespace Engel.Cone
variable {X Y J : Type} [MetricSpace X] [MetricSpace Y] [Group J] [MulAction J X]

/-- The metric quotient by the group J of deck transformations.
The comparison with an arbitrary lower bound specifies the infimum
without assuming that any closest translate exists. -/
structure QuotientMetric (J X Y : Type) [Group J] [MetricSpace X] [MetricSpace Y]
    [MulAction J X] (π : X → Y) : Prop where
  onto : Function.Surjective π
  iso : ∀ (j : J) (x y : X), dist (j • x) (j • y) = dist x y
  orbit : ∀ (j : J) (x : X), π (j • x) = π x
  lower : ∀ (x y : X) (b : ℝ), b ≤ dist (π x) (π y) ↔ ∀ j : J, b ≤ dist x (j • y)

variable {π : X → Y} (Q : QuotientMetric J X Y π)

include Q in
theorem quotient_short (x y : X) : dist (π x) (π y) ≤ dist x y := by
  simpa only [one_smul] using (Q.lower x y _).mp le_rfl 1

include Q in
theorem local_isometry {r : ℝ} {z : X} (gap : ∀ j : J, j ≠ 1 → 4*r ≤ dist z (j • z))
    {x y : X} (hx : dist x z ≤ r) (hy : dist y z ≤ r) :
    dist (π x) (π y) = dist x y := by
  apply le_antisymm (quotient_short Q x y)
  apply (Q.lower _ _ _).mpr
  intro j
  by_cases h : j = 1
  · rw [h,one_smul]
  linarith [gap j h,dist_triangle x z y,dist_triangle z x (j • z),
    dist_triangle x (j • y) (j • z),Q.iso j y z,dist_comm x z,dist_comm y z]

include Q in
theorem local_onto {r : ℝ} {z : X} (gap : ∀ j : J, j ≠ 1 → 4*r ≤ dist z (j • z))
    {u : Y} (hu : dist u (π z) ≤ r) : ∃ x, π x = u ∧ dist x z = dist u (π z) := by
  by_cases hr : r ≤ 0
  · have he := dist_eq_zero.mp (le_antisymm (hu.trans hr) dist_nonneg)
    exact ⟨z,he.symm,by rw [he,dist_self,dist_self]⟩
  obtain ⟨y,rfl⟩ := Q.onto u
  have e : dist (π z) (π y) < 2*r := by linarith [dist_comm (π z) (π y)]
  have small : ¬ ∀ j : J, 2*r ≤ dist z (j • y) := mt (Q.lower _ _ _).mpr e.not_ge
  push Not at small
  obtain ⟨k,hk⟩ := small
  refine ⟨k • y,Q.orbit _ _,?_⟩
  rw [dist_comm (k • y),dist_comm (π y)]
  apply le_antisymm _ (by simpa only [Q.orbit] using quotient_short Q z (k • y))
  apply (Q.lower _ _ _).mpr
  intro j
  by_cases h : k = j
  · rw [h]
  have hg := gap (j*k⁻¹) (fun a => h (mul_inv_eq_one.mp a).symm)
  have hi := Q.iso (j*k⁻¹) (k • y) z
  rw [← mul_smul,inv_mul_cancel_right] at hi
  linarith [dist_triangle z (j • y) ((j*k⁻¹) • z),dist_comm z (k • y)]

include Q in
theorem ball_image {r t ρ : ℝ} {z : X} (hr : r ≤ ρ/20) (ht : 2*r ≤ t)
    (sep : ∀ j : J, j ≠ 1 → min (2*t) (ρ/5) ≤ dist z (j • z)) :
    Set.BijOn π (Metric.closedBall z r) (Metric.closedBall (π z) r) ∧
      ∀ x ∈ Metric.closedBall z r, ∀ y ∈ Metric.closedBall z r, dist (π x) (π y) = dist x y := by
  have gap (j : J) (h : j ≠ 1) : 4*r ≤ dist z (j • z) :=
    (le_min (by linarith) (by linarith)).trans (sep j h)
  refine ⟨⟨fun x hx => (quotient_short Q x z).trans hx,?_,?_⟩,fun _ hx _ hy =>
    local_isometry Q gap hx hy⟩
  · intro x hx y hy e
    exact dist_eq_zero.mp (by rw [← local_isometry Q gap hx hy,e,dist_self])
  intro u hu
  obtain ⟨x,he,h⟩ := local_onto Q gap (u := u) hu
  exact ⟨x,h.trans_le hu,he⟩

end Engel.Cone
