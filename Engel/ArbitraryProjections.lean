module

public import Engel.ProjectionGap
public import Engel.FixedEnds
public import Engel.RayComparison

@[expose] public section

namespace Engel.Stage
open Cone
variable {Y : Stage} {γ β : ℝ → Y.X} {D t : ℝ} {g : Y.G}

/-- Projection shift for any power, including a zero-speed isometry.
The two feet may be chosen independently. -/
theorem fixed_ends_foot (hyp : Hyperbolic Y.X D) (hd : 0 < D) (l : Line γ)
    (ends : g ∈ Y.fixesEnds γ) (st : Y.Stable g t)
    (oriented : 0 < t → Y.AxisLine g γ) (k : ℤ)
    {x : Y.X} {u w : ℝ} (p : Foot γ x u) (q : Foot γ (g^k • x) w) :
    |w-(u+k*t)| ≤ 500*D ∧ dist x (γ u) ≤ dist (g^k • x) (γ w) + 200*D := by
  have a := fixed_ends_translation hyp hd l ends st oriented (-k) w
  rw [zpow_neg,Int.cast_neg,neg_mul,← sub_eq_add_neg] at a
  have e : dist x (γ u) ≤ dist (g^k • x) (γ w) + 200*D := by
    have z := dist_triangle x ((g^k)⁻¹ • γ w) (γ (w-k*t))
    rw [← Y.iso (g^k) x ((g^k)⁻¹ • γ w),smul_inv_smul] at z
    linarith [p (w-k*t)]
  have b := fixed_ends_translation hyp hd l ends st oriented k u
  refine ⟨?_,e⟩
  linarith [q.excess hyp l (u+k*t),dist_triangle (g^k • x) (g^k • γ u) (γ (u+k*t)),
    Y.iso (g^k) x (γ u)]

theorem signed_coordinate (s : ℝ) : ∃ e : ℝ, |e| = 1 ∧ e*|s| = s := by
  rcases le_total 0 s with h|h
  · exact ⟨1,abs_one,by rw [one_mul,abs_of_nonneg h]⟩
  exact ⟨-1,by norm_num,by rw [neg_one_mul,abs_of_nonpos h,neg_neg]⟩

/-- Bound the mixed products on the whole lines by taking the maximum
over the four ordered pairs of ray directions. -/
theorem disjoint_products
    (disjoint : ∀ e f : ℝ, |e| = 1 → |f| = 1 → ¬ Y.RayMatch γ β e f) :
    ∃ B, ∀ s t, gp (γ s) (β t) (γ 0) ≤ B := by
  have cap (e f : ℝ) (he : |e| = 1) (hf : |f| = 1) :
      ∃ B, ∀ s ≥ 0, ∀ t ≥ 0, gp (γ (e*s)) (β (f*t)) (γ 0) < B := by
    have h := disjoint e f he hf
    unfold RayMatch at h
    push Not at h
    exact h
  obtain ⟨a,ha⟩ := cap 1 1 (by norm_num) (by norm_num)
  obtain ⟨b,hb⟩ := cap 1 (-1) (by norm_num) (by norm_num)
  obtain ⟨c,hc⟩ := cap (-1) 1 (by norm_num) (by norm_num)
  obtain ⟨d,hd⟩ := cap (-1) (-1) (by norm_num) (by norm_num)
  refine ⟨max (max a b) (max c d),fun s t => ?_⟩
  obtain ⟨e,he,u⟩ := signed_coordinate s
  obtain ⟨f,hf,v⟩ := signed_coordinate t
  have split (x : ℝ) (h : |x| = 1) : x = 1 ∨ x = -1 := by
    rcases le_total 0 x with l|l
    · exact Or.inl ((abs_of_nonneg l).symm.trans h)
    exact Or.inr (by rw [abs_of_nonpos l] at h; linarith)
  rw [← u,← v]
  rcases split e he with rfl|rfl <;> rcases split f hf with rfl|rfl
  · exact le_max_of_le_left (le_max_of_le_left (ha _ (abs_nonneg s) _ (abs_nonneg t)).le)
  · exact le_max_of_le_left (le_max_of_le_right (hb _ (abs_nonneg s) _ (abs_nonneg t)).le)
  · exact le_max_of_le_right (le_max_of_le_left (hc _ (abs_nonneg s) _ (abs_nonneg t)).le)
  exact le_max_of_le_right (le_max_of_le_right (hd _ (abs_nonneg s) _ (abs_nonneg t)).le)

/-- Every projection of the second line has bounded coordinate.
This uses the nearest point inequality only at parameter zero. -/
theorem disjoint_span (l : Line γ)
    (disjoint : ∀ e f : ℝ, |e| = 1 → |f| = 1 → ¬ Y.RayMatch γ β e f) :
    ∃ i j, Span γ β i j := by
  obtain ⟨B,cap⟩ := disjoint_products disjoint
  have small (s) (hs : s ∈ feet γ β) : |s| ≤ 2*B := by
    obtain ⟨t,p⟩ := hs
    have h := cap s t
    rw [gp,l,zero_sub,abs_neg,dist_comm (γ s),dist_comm (γ 0)] at h
    linarith [p 0]
  obtain ⟨i,j,h,_⟩ := span_exists l β (B := 4*B) (by
    intro s hs t ht
    linarith [small s hs,small t ht,neg_le_abs s,le_abs_self t])
  exact ⟨i,j,h⟩

end Engel.Stage
