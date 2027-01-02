module

public import Engel.AxisSequence

@[expose] public section

namespace Engel.Stage
variable {Z : Stage} {a : Z.G} {γ : ℝ → Z.X} {t : ℝ}

structure ReversalControl (Z : Stage) (a : Z.G) (γ : ℝ → Z.X) (t : ℝ) : Prop where
  stop : ∀ {h v q σ}, (σ = 1 ∨ σ = -1) → Z.Reversal γ h v t q σ → q < 2*t-4*10^16
  exclude : ∀ (h : Z.G) (v q : ℕ → ℝ),
    (∀ i < 8, Z.Reversal γ (W a h i) (v i) t (q i) (-1)) →
    (∀ i < 8, t-10^16 ≤ q i) →
    (∀ i < 7, |v (i+1) - (v i-t)| ≤ 12*10^16) → False

theorem torsion_free_control [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    (cover : Z.CompactCover) (seg : Z.Segments) (hyp : Hyperbolic Z.X (10^8))
    (width : Z.AxisWidth) (free : ∀ g : Z.G, IsOfFinOrder g → g = 1)
    (axis : Z.AxisLine a γ) (st : Z.Stable a t) (long : 10^25 ≤ t) :
    Z.ReversalControl a γ t := by
  have impossible {h v q σ} (unit : σ = 1 ∨ σ = -1)
      (rev : Z.Reversal γ h v t q σ) (big : t-10^16 ≤ q) : False := by
    have sw := rev.exchange hyp axis st unit (by linarith) 1 (by norm_num; linarith)
      (by norm_num; linarith)
    have d : dist (γ v) (γ (v-σ*((1:ℤ)*t))) = t := by
      rw [axis.1,sub_sub_cancel]
      rcases unit with rfl|rfl <;> norm_num [abs_of_nonneg (by linarith : 0 ≤ t)]
    have sq (g : Z.G) : Z.disp g (γ v) ≤ Z.disp (g^2) (γ v) + 10*10^20 := by
      by_cases fin : IsOfFinOrder g
      · rw [free g fin,one_pow]; linarith
      exact infinite_square cover seg hyp width fin _
    linarith [sw.twice,sw.far,sq (a^(-((1:ℤ)*σ))*h*a^(-σ))]
  refine ⟨fun unit rev => ?_,fun h v q rev big _ =>
    impossible (Or.inr rfl) (rev 0 (by decide)) (big 0 (by decide))⟩
  by_contra! high
  exact impossible unit rev (by linarith)

end Engel.Stage

namespace Engel.ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    {γ : ℝ → Z.X} {a : Z.G} {t : ℝ}

include A in
theorem reversal_control {r : NC.Size} (hl : 1 ≤ L) (compat : ∀ v, A.Compatible v r)
    (floor : A.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (seg' : Z.Segments)
    (hyp' : Hyperbolic Z.X (10^8)) (alt : A.SquareAlternative)
    (axis : Z.AxisLine a γ) (st : Z.Stable a t) (long : 10^25 ≤ t) :
    Z.ReversalControl a γ t := by
  have inf := Stage.stable_infinite st (by linarith)
  exact ⟨fun unit rev => A.no_restart hyp' alt axis st long inf unit rev,
    fun h => A.no_reversal_run hl compat floor hist seg hyp seg' hyp' alt axis st long inf (h := h)⟩

end Engel.ConeAction
