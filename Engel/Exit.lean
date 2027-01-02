module

public import Engel.Energy

@[expose] public section

/-! Counting long translations from the projection inequalities of Section 9.
The bounds concern indices strictly less than R. -/
namespace Engel

/-- q is the projection span and g is the distance between the two axes.
Only the upper half of (25) and the stated consequences of (24) are needed. -/
structure AxisBounds (R : ℕ) (t : ℝ) (q g : ℕ → ℝ) (H : ℝ) (N M : ℕ) : Prop where
  tolerance : 2 ≤ H
  translation : 10*H ≤ t
  first : 2*q 0 ≤ N*t
  gap : ∀ i < R, g i < 2^M
  nonneg : ∀ i < R, 0 ≤ g i
  small : ∀ i < R, H/2 < g i → q i ≤ H/2
  low : ∀ i, i+1 < R → q i < t-H → 2*g i+t-q i-H/2 ≤ g (i+1)
  high : ∀ i, i+1 < R → t+H < q i → q (i+1) ≤ q i-t+H/2
  restart : ∀ i, i+1 < R → t-H ≤ q i → q i ≤ t+H → q (i+1) < 2*t-4*H
  run : ∀ i, i+9 < R → ∃ j, i ≤ j ∧ j ≤ i+9 ∧ (q j < t-H ∨ t+H < q j)

theorem exit_count {R N M : ℕ} {q g : ℕ → ℝ} {t H : ℝ}
    (h : AxisBounds R t q g H N M) (size : N + M + 12 ≤ R) : False := by
  have hh := h.tolerance
  have ht := h.translation
  have start : ∃ i ≤ N, q i ≤ t+H := by
    by_contra! bad
    have drop (i : ℕ) (hi : i ≤ N) : 2*q i + i*t ≤ 2*q 0 := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hl := h.high i (by omega) (bad i (by omega))
        rw [Nat.cast_succ]
        linarith [ih (by omega)]
    linarith [drop N le_rfl,bad N le_rfl,h.first]
  obtain ⟨i,hi,he⟩ := start
  have fall : ∃ l ≤ N+10, q l < t-H := by
    by_contra! none
    have bound (j : ℕ) (hj : i ≤ j) (hj' : j ≤ i+9) : q j ≤ t+H := by
      induction j, hj using Nat.le_induction with
      | base => exact he
      | succ j hij ih =>
        have hs := h.restart j (by omega) (none j (by omega)) (ih (by omega))
        by_contra! big
        linarith [h.high (j+1) (by omega) big,none (j+2) (by omega)]
    obtain ⟨j,hj,hj',hl|hl⟩ := h.run i (by omega)
    · exact hl.not_ge (none j (by omega))
    · exact hl.not_ge (bound j hj hj')
  obtain ⟨l,hl,hq⟩ := fall
  have grow (j : ℕ) (hj : j ≤ M) : H/2 < g (l+1+j) ∧ (2:ℝ)^j ≤ g (l+1+j) := by
    induction j with
    | zero =>
      have h₀ := h.low l (by omega) hq
      rw [pow_zero,Nat.add_zero]
      constructor <;> linarith [h.nonneg l (by omega)]
    | succ j ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have hs := h.small _ (by omega) h₁
      have h₃ := h.low (l+1+j) (by omega) (by linarith)
      rw [pow_succ,← Nat.add_assoc]
      constructor <;> linarith
  exact (h.gap (l+1+M) (by omega)).not_ge (grow M le_rfl).2

namespace Stage
variable {Y : Stage} {a b : Y.G} {t : ℝ}

theorem stable_conjugate (h : Y.Stable a t) (hc : IsConj a b) : Y.Stable b t := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  intro x
  have he (n : ℕ) : Y.disp ((g*a*g⁻¹)^n) x = Y.disp (a^n) (g⁻¹ • x) := by
    change Y.disp (((MulAut.conj g) a)^n) x = _
    rw [← map_pow,MulAut.conj_apply]
    unfold disp
    rw [← Y.iso g (g⁻¹ • x), smul_inv_smul, mul_smul,mul_smul]
  simp only [he]
  exact h (g⁻¹ • x)

end Stage
end Engel
