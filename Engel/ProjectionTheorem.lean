module

public import Engel.ExitMargin

@[expose] public section

namespace Engel.Stage
open Bounds
variable {Z : Stage} {p u : ℕ}
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

omit [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X] in
theorem free_finite (free : ∀ g : Z.G, IsOfFinOrder g → g = 1) : Z.FiniteControl := by
  intro S fin x d nn _ g hg
  rw [free g (NC.finite_order _ g hg),disp,one_smul,dist_self]
  linarith

theorem tree_width (cover : Z.CompactCover) (seg : Z.Segments) (hyp : Hyperbolic Z.X (10^8))
    (tree : ∀ a t, Z.Stable a t → 0 < t → (10:ℝ)^27/100 ≤ t) : Z.AxisWidth := by
  intro g inf γ ax x
  obtain ⟨t,ht,st⟩ := positive_length cover seg hyp (by norm_num) inf
  have l := tree g t st ht
  linarith [long_axis hyp (by norm_num) ax st (by linarith) x]

/-- For each conjugate pair, the same sequence of actual projection
intervals works on every non-elementary prefix of bounded energy. -/
theorem projections (lo : 2^(10^35 : ℕ) < u) (hi : u < 2^(3*(5*10^34) : ℕ))
    (cover : Z.CompactCover) (seg : Z.Segments) (hyp : Hyperbolic Z.X (10^8))
    (hist : History (c u) p Z.G) (odd : Odd p)
    (initial : Z.DisplacementBound (10^15) (A u)) (width : Z.AxisWidth)
    (ctrl : ∀ a γ t, Z.AxisLine a γ → Z.Stable a t → 10^25 ≤ t → Z.ReversalControl a γ t)
    (a b : Z.G) (t : ℝ) (st : Z.Stable a t) (large : (10:ℝ)^27/100 ≤ t) (conj : IsConj a b) :
    ∃ q g H N M, N + M + 12 ≤ R u ∧ ∀ r : ℕ, 0 < r →
      (∀ j < r, ¬ Z.elementary a (W a b j) ∧ Z.energy a (W a b j) ≤ U u) →
        AxisBounds r t q g H N M := by
  have long : 10^25 ≤ t := by linarith
  obtain ⟨γ,ax⟩ := axis_exists cover seg hyp (by norm_num) (stable_infinite st (by linarith))
  have bound := geometric_displacement (d := 10*t) cover seg hyp (by norm_num) hist odd
    (by norm_num) (Nat.cast_nonneg _) initial (by linarith)
  have pos : 0 < t := by linarith
  obtain ⟨S⟩ := axis_sequence hyp ax st long conj bound (by positivity)
  obtain ⟨size,first,cap⟩ := margins u lo hi long
  exact ⟨S.span,S.gap,10^16,R u/2,10*c u,size,fun _ =>
    S.measured_bounds hyp ax st long conj (ctrl a γ t ax st long) width first cap⟩

end Engel.Stage
