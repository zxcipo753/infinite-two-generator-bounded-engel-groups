module

public import Engel.OrbitMetric
public import Mathlib.Topology.Covering.Quotient

@[expose] public section

namespace Engel.Cone
open Metric Topology
variable {X Y J : Type} [MetricSpace X] [MetricSpace Y] [Group J] [MulAction J X]
    {π : X → Y} {ρ : ℝ} {S : Set X}

theorem away_gap (hr : 0 < ρ)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*ρ ≤ dist x y)
    (kernel : ∀ x : X, ∀ t ≥ (0:ℝ), (∀ w ∈ S, t ≤ dist x w) →
      ∀ j : J, j ≠ 1 → min (2*t) (ρ/5) ≤ dist x (j • x))
    (x : X) (hx : x ∉ S) : ∃ t : ℝ, 0 < t ∧ ∀ j : J, j ≠ 1 → t ≤ dist x (j • x) := by
  have aux : ∃ t : ℝ, 0 < t ∧ ∀ w ∈ S, t ≤ dist x w := by
    by_cases h : ∀ w ∈ S, ρ ≤ dist x w
    · exact ⟨ρ,hr,h⟩
    push Not at h
    obtain ⟨w,hw,small⟩ := h
    refine ⟨dist x w,dist_pos.mpr (fun e => hx (e.symm ▸ hw)),?_⟩
    intro y hy
    by_cases e : w = y
    · exact e ▸ le_rfl
    linarith [apart w hw y hy e,dist_triangle w x y,dist_comm x w]
  obtain ⟨t,ht,h⟩ := aux
  exact ⟨_,by positivity,kernel x t ht.le h⟩

theorem discrete_moves (hr : 0 < ρ)
    (inv : ∀ j : J, ∀ x ∈ S, j • x ∈ S)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*ρ ≤ dist x y)
    (kernel : ∀ x : X, ∀ t ≥ (0:ℝ), (∀ w ∈ S, t ≤ dist x w) →
      ∀ j : J, j ≠ 1 → min (2*t) (ρ/5) ≤ dist x (j • x)) :
    Orbit.DiscreteMoves J X := by
  intro x
  by_cases hx : x ∈ S
  · exact ⟨_,by positivity,fun j h => apart x hx _ (inv j x hx) (Ne.symm h)⟩
  obtain ⟨t,ht,h⟩ := away_gap hr apart kernel x hx
  exact ⟨t,ht,fun j hj => h j (by rintro rfl; exact hj (one_smul _ _))⟩

theorem open_quotient (Q : QuotientMetric J X Y π) : IsOpenMap π ∧ IsQuotientMap π := by
  have cont : Continuous π := Metric.continuous_iff.mpr fun x ε he =>
    ⟨ε,he,fun _ h => (quotient_short Q _ _).trans_lt h⟩
  suffices h : IsOpenMap π from ⟨h,h.isQuotientMap cont Q.onto⟩
  intro U hu
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hu x hx
  refine ⟨r,hr,?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := Q.onto y
  have lt : dist (π x) (π z) < r := by rw [dist_comm]; exact hy
  have a := mt (Q.lower x z r).mpr lt.not_ge
  push Not at a
  obtain ⟨j,hj⟩ := a
  exact ⟨_,sub (mem_ball.mpr (by rw [dist_comm]; exact hj)),Q.orbit j z⟩

theorem covering (Q : QuotientMetric J X Y π)
    (fiber : ∀ {x y}, π x = π y → ∃ j : J, j • y = x)
    (hr : 0 < ρ) (inv : ∀ j : J, ∀ x ∈ S, j • x ∈ S)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2*ρ ≤ dist x y)
    (kernel : ∀ x : X, ∀ t ≥ (0:ℝ), (∀ w ∈ S, t ≤ dist x w) →
      ∀ j : J, j ≠ 1 → min (2*t) (ρ/5) ≤ dist x (j • x)) :
    IsCoveringMapOn π (π '' S)ᶜ := by
  have : ContinuousConstSMul J X := ⟨fun j =>
    (Isometry.of_dist_eq (Q.iso j)).continuous⟩
  have eq : ∀ {x y}, π x = π y ↔ x ∈ MulAction.orbit J y :=
    fun {_ _} => ⟨fiber,by rintro ⟨j,rfl⟩; exact Q.orbit _ _⟩
  have dis (x : X) : ∃ U ∈ 𝓝 x, ∀ j : J, ((j • ·) '' U ∩ U).Nonempty → j • x = x := by
    obtain ⟨t,ht,h⟩ := discrete_moves hr inv apart kernel x
    refine ⟨ball x (t/2),ball_mem_nhds _ (half_pos ht),?_⟩
    rintro j ⟨_,⟨y,hy,rfl⟩,hy'⟩
    rw [mem_ball] at hy hy'
    by_contra ne
    linarith [h j ne,dist_triangle x (j • y) (j • x),Q.iso j y x,dist_comm x (j • y)]
  have cov := (open_quotient Q).2.isCoveringMapOn_of_smul_disjoint eq dis
  intro y hy
  obtain ⟨x,rfl⟩ := Q.onto y
  have hx : x ∉ S := fun h => hy ⟨x,h,rfl⟩
  obtain ⟨t,ht,h⟩ := away_gap hr apart kernel x hx
  apply cov
  refine ⟨x,(Subgroup.eq_bot_iff_forall _).mpr ?_,rfl⟩
  intro j hj
  by_contra ne
  have e := h j ne
  rw [show j • x = x from hj,dist_self] at e
  exact ht.not_ge e

end Engel.Cone
