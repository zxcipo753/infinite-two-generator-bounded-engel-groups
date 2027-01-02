module

public import Engel.ProjectionTheorem

@[expose] public section

namespace Engel
open Bounds NC

/-- Consequences of a step used to measure future strings of axes. -/
structure Retained (Z : Stage) (u : ℕ) (r : Size) : Prop where
  history : History r.c r.p Z.G
  width : Z.AxisWidth
  finite : Z.FiniteControl
  displacement : Z.DisplacementBound (10^15) (A u)
  control : ∀ a γ t, Z.AxisLine a γ → Z.Stable a t → 10^25 ≤ t → Z.ReversalControl a γ t

namespace Retained
variable {Y Z : Stage} {u : ℕ} {r : Size} {f : Y.G →* Z.G}
    [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem start (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (marks : Words →* Y.G) (_onto : Function.Surjective marks)
    (tree : ∀ a t, Y.Stable a t → 0 < t → (10:ℝ)^27/100 ≤ t)
    (free : ∀ g : Y.G, IsOfFinOrder g → g = 1)
    (initial : Y.DisplacementBound (10^15) (A u)) : Retained Y u r := by
  have w := Stage.tree_width cover seg hyp tree
  exact ⟨first_history free,w,Stage.free_finite free,initial,
    fun _ _ _ => Stage.torsion_free_control cover seg hyp w free⟩

theorem advance (old : Retained Y u r) (cls : r.c = c u)
    (B : ConeAction Y Z f (invEps u) (10^35))
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (cover' : Z.CompactCover) (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (ch : B.Chords)
    (step : (∀ g : Z.G, IsOfFinOrder g → g = 1) ∨
      (B.Radii ∧ B.ConeAxes ∧ (∀ v, B.StabilizerInput v r) ∧ B.LengthFloor))
    (marks : Words →* Z.G) (_onto : Function.Surjective marks) : Retained Z u r := by
  have hl : 1 ≤ (invEps u:ℝ) := (by norm_num : (1:ℝ) ≤ 10^20).trans (Bounds.width u)
  have wd := B.restore_width (Bounds.width u) ch cover seg hyp old.width seg' hyp'
  have hist : History (c u) r.p Y.G := by rw [← cls]; exact old.history
  have disp := B.restore_displacement cover seg hyp hist (odd r) old.displacement seg' hyp'
  rcases step with free|⟨radii,axes,up,floor⟩
  · exact ⟨first_history free,wd,Stage.free_finite free,disp,
      fun _ _ _ => Stage.torsion_free_control cover' seg' hyp' wd free⟩
  have big := finite_scale u
  have compat := fun v => B.from_stabilizer (up v)
  have models := fun v => B.model_of_compatible v (compat v)
  have next := History.next f old.history (B.history_step hl compat floor old.history seg hyp seg' hyp')
  have ctrl := B.restore_finite big ch axes seg hyp old.width old.finite seg' hyp' models floor
  have sq := B.restore_squares big ch radii axes seg hyp old.width old.finite
    cover' seg' hyp' wd models floor next
  exact ⟨next,wd,ctrl,disp,fun _ _ _ =>
    B.reversal_control hl compat floor old.history seg hyp seg' hyp' sq⟩

theorem projections (h : Retained Y u r) (cls : r.c = c u)
    (lo : 2^(10^35 : ℕ) < u) (hi : u < 2^(3*(5*10^34) : ℕ))
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (a b : Y.G) (t : ℝ) (st : Y.Stable a t) (large : (10:ℝ)^27/100 ≤ t) (conj : IsConj a b) :
    ∃ q g H N M, N + M + 12 ≤ R u ∧ ∀ l : ℕ, 0 < l →
      (∀ j < l, ¬ Y.elementary a (W a b j) ∧ Y.energy a (W a b j) ≤ U u) →
        AxisBounds l t q g H N M := by
  have hist : History (c u) r.p Y.G := by rw [← cls]; exact h.history
  exact Stage.projections lo hi cover seg hyp hist (odd r) h.displacement h.width h.control
    a b t st large conj

end Retained
end Engel
