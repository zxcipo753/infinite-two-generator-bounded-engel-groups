module

public import Engel.StageInduction

@[expose] public section

namespace Engel.Bounds

/-- The two tolerances of Section 7. The cone radius is fixed at 10^35. -/
noncomputable def pairError (u : ℕ) : ℝ := 10^20 * 2^(m u) * 10^35
noncomputable def pairTest (u : ℕ) : ℝ := 10^20 * pairError u
noncomputable def unitLength (u : ℕ) : ℝ := (L u : ℝ) / 2^(m u)

theorem pairTest_eq (u : ℕ) : pairTest u = 10^75 * (2:ℝ)^(m u) := by
  unfold pairTest pairError
  ring

theorem unitLength_eq (u : ℕ) :
    unitLength u = 10^120 * 2^(m u) * (V u : ℝ)^2 := by
  unfold unitLength L
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_pow,two_mul,pow_add]
  apply (div_eq_iff (by positivity : (2:ℝ)^m u ≠ 0)).mpr
  ring

theorem pair_arithmetic {a c v k : ℝ} (av : a ≤ v) (cv : c+12 ≤ v)
    (hv : 1 ≤ v) (hk : 1 ≤ k) :
    1000*(10^75*k + a + 100*(c+12)*(3*(10^75*k)+10^15)) <
      10^120*k*v^2 := by
  have h := mul_le_mul_of_nonneg_right cv (by linarith : 0 ≤ 3*(10^75*k)+10^15)
  have vk := mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ v)
  have e := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ k)
  have f := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ k*v)
  linarith

theorem pair_margins (u : ℕ) :
    10^75 ≤ pairTest u ∧ 10^10*pairTest u < unitLength u ∧
    1000*((A u:ℝ) + 100*((c u:ℝ)+12)*(3*pairTest u + 10^15)) < unitLength u := by
  rw [unitLength_eq,pairTest_eq]
  have hk : 1 ≤ (2:ℝ)^(m u) := one_le_pow₀ (by norm_num)
  have av : (A u:ℝ) ≤ V u := by exact_mod_cast (show A u ≤ V u by unfold V; omega)
  have cv : (c u:ℝ)+12 ≤ V u := by
    exact_mod_cast (show c u + 12 ≤ V u by unfold V; omega)
  have hv : (1:ℝ) ≤ V u := by linarith [Nat.cast_nonneg (α := ℝ) (c u)]
  refine ⟨by linarith,?_,by linarith [pair_arithmetic av cv hv hk]⟩
  have le := mul_le_mul_of_nonneg_left (one_le_pow₀ hv (n := 2)) (by linarith : 0 ≤ (2:ℝ)^(m u))
  linarith

end Engel.Bounds
