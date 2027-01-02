module

public import Engel.Scale

@[expose] public section

namespace Engel.Bounds
open Real

noncomputable def cutoff (b : ℕ) : ℝ := 2^(100000*b)

theorem radial_cap (b : ℕ) (hb : 0 < b) : π * sinh (105*b) ≤ cutoff b := by
  have h : sinh (105*b) ≤ exp (105*b) := by
    rw [sinh_eq]; linarith [exp_pos (105*b),exp_pos (-(105*b))]
  calc
    _ ≤ 4 * exp (105*b) := mul_le_mul pi_lt_four.le h
      (sinh_nonneg_iff.mpr (by positivity)) (by norm_num)
    _ = (2:ℝ)^2 * (exp 1)^(105*b) := by rw [exp_one_pow]; push_cast; ring
    _ ≤ (2:ℝ)^2 * ((2:ℝ)^2)^(105*b) := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le
        (by linarith [exp_one_lt_d9]) _) (by norm_num)
    _ ≤ _ := by
      unfold cutoff
      rw [← pow_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem cutoff_gap (b : ℕ) (hb : b ≤ 10^29) :
    2*cutoff b < 10*π*sinh (10^35) := by
  have h : (2:ℝ)^(10^35 : ℕ) ≤ sinh (10^35) := by
    have aux (r : ℕ) (h : 2^r < rounded r) : (2:ℝ)^r ≤ sinh r := by
      have ht : ((2^r : ℕ) : ℝ) < sinh r := Nat.lt_ceil.mp h
      exact_mod_cast ht.le
    have m := aux _ radius.1
    rw [Nat.cast_pow,Nat.cast_ofNat] at m
    exact m
  have c : cutoff b ≤ (2:ℝ)^(10^35 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact (mul_le_mul_of_nonneg_left (c.trans h) (by norm_num : (0:ℝ) ≤ 2)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith [pi_gt_three]) (sinh_pos_iff.mpr (by positivity)))

theorem short_count {c n : ℕ} {u : ℝ} (hc : 0 < c) (cap : u < 2^(9*c))
    (a : ℕ → ℝ) (low : 1 ≤ a 0)
    (inc : ∀ i, i+1 < n → (3/2:ℝ)*a i ≤ a (i+1))
    (hi : ∀ i < n, a i ≤ u) : n < 20*c := by
  by_contra! big
  have h (i : ℕ) (e : 2*i < n) : 2^i ≤ a (2*i) := by
    induction i with
    | zero => simpa using low
    | succ i ih =>
      rw [pow_succ,Nat.mul_succ]
      linarith [inc (2*i) (by omega),inc (2*i+1) (by omega),ih (by omega),
        pow_pos (by norm_num : (0:ℝ) < 2) i]
  exact cap.not_ge ((h (9*c) (by omega)).trans (hi _ (by omega)))

end Engel.Bounds
