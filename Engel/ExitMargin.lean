module

public import Engel.MeasuredBounds

@[expose] public section

namespace Engel.Bounds

theorem span_margin {x C t N : ℝ} (big : 12 ≤ x) (cut : 10^6 ≤ C)
    (half : x*C ≤ 3*N) (long : 10^25 ≤ t) :
    2*(10^6*(x+10)*C + 100*(x+12)*(10*t+10^15) + 1000*10^8) ≤ N*t := by
  have xp : 0 ≤ x := by linarith
  have tp : 0 ≤ t := by linarith
  have cp : 0 ≤ C := by linarith
  have xc := mul_le_mul_of_nonneg_right big cp
  have xt := mul_le_mul_of_nonneg_right big tp
  have xtc := mul_le_mul_of_nonneg_right cut (mul_nonneg xp tp)
  have tcx := mul_le_mul_of_nonneg_right long (mul_nonneg xp cp)
  have e := mul_le_mul_of_nonneg_right long xp
  have f := mul_le_mul_of_nonneg_right half tp
  linarith

theorem count_margin (x C : ℕ) (big : 12 ≤ x) (cut : 128 ≤ C) :
    x*C/2+10*x+12 ≤ x*C ∧ x*C ≤ 3*(x*C/2) := by
  have z := Nat.mul_le_mul_left x cut
  omega

theorem gap_margin {x y : ℕ} (big : 12 ≤ x) (cap : y < 2^(9*x)) :
    (y:ℝ)+2*10^20 < 2^(10*x) := by
  have e : (2:ℝ)*10^20 ≤ 2^(9*x) := (by norm_num : (2:ℝ)*10^20 ≤ 2^70).trans
    (pow_le_pow_right₀ (by norm_num) (by omega))
  have k : (y:ℝ) < 2^(9*x) := by exact_mod_cast cap
  calc
    _ < 2^(9*x) + (2:ℝ)^(9*x) := add_lt_add_of_lt_of_le k e
    _ = 2^(9*x+1) := by rw [pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem natural_margins (x C y : ℕ) (big : 12 ≤ x) (cut : 10^6 ≤ C) (cap : y < 2^(9*x))
    {t : ℝ} (long : 10^25 ≤ t) :
    x*C/2+10*x+12 ≤ x*C ∧
    2*((↑(10^6*(x+10)*C:ℕ):ℝ)+100*((x:ℝ)+12)*(10*t+10^15)+1000*10^8) ≤ (↑(x*C/2:ℕ):ℝ)*t ∧
    (y:ℝ)+2*10^20 < 2^(10*x) := by
  have counts := count_margin _ _ big ((by decide : 128 ≤ 10^6).trans cut)
  refine ⟨counts.1,?_,gap_margin big cap⟩
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat]
  apply span_margin _ _ _ long
  · exact_mod_cast big
  · exact_mod_cast cut
  exact_mod_cast counts.2

theorem cutoff_million (n : ℕ) (hn : 20 ≤ n) : 10^6 ≤ (2:ℕ)^n :=
  (by decide : 10^6 ≤ (2:ℕ)^20).trans (Nat.pow_le_pow_right (by decide) hn)

theorem margins (u : ℕ) (lo : 2^(10^35 : ℕ) < u) (hi : u < 2^(3*(5*10^34) : ℕ))
    {t : ℝ} (long : 10^25 ≤ t) :
    R u/2+10*c u+12 ≤ R u ∧
    2*((A u:ℝ)+100*((c u:ℝ)+12)*(10*t+10^15)+1000*10^8) ≤ (↑(R u/2:ℕ):ℝ)*t ∧
    (U u:ℝ)+2*10^20 < 2^(10*c u) := by
  unfold R A
  exact natural_margins _ _ _ (large u lo) (cutoff_million _ (by decide)) (energy u lo hi) long

end Engel.Bounds
