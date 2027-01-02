module

public import Engel.ProjectionReversal
public import Engel.Assembly

@[expose] public section

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ β : ℝ → Z.X} {t v l r m n : ℝ} {h : Z.G} {σ : ℤ}

variable {a b : Z.G}

theorem AxisLine.conjugate (axis : Z.AxisLine a γ) (g : Z.G) :
    Z.AxisLine (g*a*g⁻¹) (fun s => g • γ s) := by
  have move (x : Z.G) (e : ℝ) (endpt : Z.SharesEnd γ x e) :
      Z.SharesEnd (fun s => g • γ s) (g*x*g⁻¹) e := by
    intro B
    obtain ⟨R,N,cap⟩ := endpt B
    refine ⟨R,N,fun r hr i hi => ?_⟩
    change B ≤ gp (g • γ (e*r)) ((((MulAut.conj g) x)^i) • (g • γ 0)) (g • γ 0)
    rw [← map_pow,MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,gp,Z.iso,Z.iso,Z.iso]
    exact cap r hr i hi
  refine ⟨move_line g axis.1,move _ _ axis.2.1,?_⟩
  rw [show (g*a*g⁻¹)⁻¹ = g*a⁻¹*g⁻¹ by group]
  exact move _ _ axis.2.2

theorem stable_infinite (st : Z.Stable a t) (pos : 0 < t) : ¬ IsOfFinOrder a :=
  fun fin => pos.ne' (tendsto_nhds_unique (st Z.base) (stable_zero fin Z.base))

/-- Lines and the extremes of their two sets of feet. Coordinates
outside the non-elementary part of the sequence are immaterial. -/
structure AxisSequence (Z : Stage) (a b : Z.G) (γ : ℝ → Z.X) (B : ℝ) where
  β : ℕ → ℝ → Z.X
  m : ℕ → ℝ
  n : ℕ → ℝ
  l : ℕ → ℝ
  r : ℕ → ℝ
  axis : ∀ i, Z.AxisLine (W a b i) (β i)
  step : ∀ i, β (i+1) = fun s => W a b i • γ s
  primary : ∀ i, ¬ Z.elementary a (W a b i) → Span γ (β i) (m i) (n i)
  secondary : ∀ i, ¬ Z.elementary a (W a b i) → Span (β i) γ (l i) (r i)
  cap : ∀ i, ¬ Z.elementary a (W a b i) → n i-m i ≤ B+1000*10^8

theorem axis_sequence (hyp : Hyperbolic Z.X (10^8)) (ax : Z.AxisLine a γ)
    (st : Z.Stable a t) (long : 10^25 ≤ t) (conj : IsConj a b)
    {B : ℝ} (bound : Z.DisplacementBound (10*t) B) (nn : 0 ≤ B) :
    Nonempty (Z.AxisSequence a b γ B) := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp conj
  let h := g*a*g⁻¹
  let β : ℕ → ℝ → Z.X
    | 0 => fun s => g • γ s
    | i+1 => fun s => W a h i • γ s
  have axes (i : ℕ) : Z.AxisLine (W a h i) (β i) := by
    cases i with
    | zero => exact ax.conjugate g
    | succ i => exact ax.conjugate (W a h i)
  have pts (i : ℕ) : ∃ m n l r, ¬ Z.elementary a (W a h i) →
      Span γ (β i) m n ∧ Span (β i) γ l r ∧ n-m ≤ B+1000*10^8 := by
    by_cases ne : ¬ Z.elementary a (W a h i)
    · have ne' : ¬ Z.elementary (W a h i) a := by
        rw [elementary,Set.pair_comm]; exact ne
      have sh := stable_conjugate st (Z.conj_W a h (isConj_iff.mpr ⟨g,rfl⟩) i)
      obtain ⟨m,n,x,e⟩ := axis_span hyp (by norm_num) ax (axes i) st sh (by linarith) ne bound nn
      obtain ⟨l,r,y,_⟩ := axis_span hyp (by norm_num) (axes i) ax sh st (by linarith) ne' bound nn
      exact ⟨m,n,l,r,fun _ => ⟨x,y,e⟩⟩
    exact ⟨0,0,0,0,fun e => (ne e).elim⟩
  choose m n l r laws using pts
  exact ⟨⟨β,m,n,l,r,axes,fun _ => rfl,fun i e => (laws i e).1,
    fun i e => (laws i e).2.1,fun i e => (laws i e).2.2⟩⟩

end Engel.Stage
