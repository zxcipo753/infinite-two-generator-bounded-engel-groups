module

public import Engel.Reversal

@[expose] public section

namespace Engel.ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    {γ : ℝ → Z.X} {a h : Z.G} {t : ℝ}

include A in
theorem no_restart (hyp : Hyperbolic Z.X (10^8)) (alt : A.SquareAlternative)
    (axis : Z.AxisLine a γ) (stable : Z.Stable a t) (long : 10^25 ≤ t)
    (inf : ¬ IsOfFinOrder a) {v q : ℝ} {σ : ℤ} (unit : σ = 1 ∨ σ = -1)
    (rev : Z.Reversal γ h v t q σ) : q < 2*t-4*10^16 := by
  by_contra! large
  have eq (k : ℤ) (pos : 0 ≤ k) (cap : k ≤ 2) :=
    rev.exchange hyp axis stable unit (by linarith) k
      (mul_nonneg (by exact_mod_cast pos : (0:ℝ) ≤ k) (by linarith))
      (by nlinarith [show (k:ℝ) ≤ 2 by exact_mod_cast cap])
  have one := eq 1 (by decide) (by decide)
  have two := eq 2 (by decide) le_rfl
  have d₁ : dist (γ v) (γ (v-σ*((1:ℤ)*t))) = t := by
    rw [axis.1,sub_sub_cancel]
    rcases unit with rfl|rfl <;> norm_num [abs_of_nonneg (by linarith : 0 ≤ t)]
  have on : dist (γ v) (γ (v-σ*((1:ℤ)*t))) +
      dist (γ (v-σ*((1:ℤ)*t))) (γ (v-σ*((2:ℤ)*t))) =
      dist (γ v) (γ (v-σ*((2:ℤ)*t))) := by
    rw [d₁,axis.1,axis.1]
    push_cast
    rw [show v-σ*(1*t)-(v-σ*(2*t)) = (σ:ℝ)*t by ring,sub_sub_cancel,abs_mul,abs_mul]
    rcases unit with rfl|rfl <;> norm_num [abs_of_nonneg (by linarith : 0 ≤ t),
      abs_of_nonneg (by linarith : 0 ≤ 2*t)] <;> linarith
  have fin := A.nested_exchange hyp alt one two on (by linarith)
  have ratio : (a^(-((2:ℤ)*σ))*h*a^(-σ))*(a^(-((1:ℤ)*σ))*h*a^(-σ))⁻¹ = a^(-σ) := by
    rw [show -(2*σ) = -σ + -(1*σ) by ring,zpow_add]
    group
  rw [ratio] at fin
  rcases unit with rfl|rfl
  · rw [zpow_neg,zpow_one] at fin
    exact inf (by simpa using fin.inv)
  rw [neg_neg,zpow_one] at fin
  exact inf fin

include A in
/-- Start at the second index of a proposed ten-term central run.
Eight instances of (27) and seven successive footpoint comparisons
would produce the eight forbidden aligned rotations. -/
theorem no_reversal_run {r : NC.Size} (hl : 1 ≤ L) (compat : ∀ v, A.Compatible v r)
    (floor : A.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (seg' : Z.Segments)
    (hyp' : Hyperbolic Z.X (10^8)) (alt : A.SquareAlternative)
    (axis : Z.AxisLine a γ) (stable : Z.Stable a t) (long : 10^25 ≤ t)
    (inf : ¬ IsOfFinOrder a) (v q : ℕ → ℝ)
    (rev : ∀ i < 8, Z.Reversal γ (W a h i) (v i) t (q i) (-1))
    (span : ∀ i < 8, t-10^16 ≤ q i)
    (step : ∀ i < 7, |v (i+1) - (v i-t)| ≤ 12*10^16) : False := by
  have drift (i : ℕ) (hi : i < 8) : |v i + i*t - v 0| ≤ i*(12*10^16) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,abs_le]
      obtain ⟨l,r⟩ := abs_le.mp (ih (by omega))
      obtain ⟨u,w⟩ := abs_le.mp (step i (by omega))
      constructor <;> linarith
  have d : dist (γ (v 0)) (γ (v 0+t)) = t := by
    rw [axis.1,show v 0-(v 0+t) = -t by ring,abs_neg,abs_of_nonneg (by linarith)]
  apply A.exclude_exchanges hl compat floor hist seg hyp seg' hyp' alt (h := h) inf
    (x := γ (v 0)) (y := γ (v 0+t)) (e := 1000*10^16) (by linarith)
  intro i hi
  have cap : |v i + i*t - v 0| ≤ 84*10^16 := by
    have ci : (i:ℝ) ≤ 7 := by exact_mod_cast (show i ≤ 7 by omega)
    linarith [drift i hi]
  have cap' : |v i + t + i*t - (v 0+t)| ≤ 84*10^16 := by
    rwa [show v i + t + i*t - (v 0+t) = v i + i*t - v 0 by ring]
  have sw := (rev i hi).exchange hyp' axis stable (Or.inr rfl)
    (by linarith [span i hi]) 1 (by norm_num; linarith) (by norm_num; linarith [span i hi])
  norm_num at sw
  have joint := sw.relocate hyp' axis stable i (v 0) (v 0+t) _ cap cap'
  have e : a^i*(a*W a h i*a)*(a^i)⁻¹ = rotation a h i := by
    rw [rotation,pow_succ]
    group
  rw [e] at joint
  exact ⟨joint.1.trans (by norm_num),joint.2.trans (by norm_num)⟩

end Engel.ConeAction
