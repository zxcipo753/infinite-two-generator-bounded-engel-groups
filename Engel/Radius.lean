module

public import Engel.Sharp
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Engel.Bounds

noncomputable def rounded (r : ℕ) : ℕ := ⌈Real.sinh r⌉₊

theorem rounding (a : ℕ) (ha : 5 ≤ 2*a) :
    2^(2*a) < rounded (2*a) ∧ rounded (2*a) < 2^(3*a) := by
  have lo : 3 * (2:ℝ)^(2*a) < Real.exp ↑(2*a : ℕ) := by
    rw [← Real.exp_one_pow]
    calc
      _ < ((4/3:ℝ)^5) * 2^(2*a) := by gcongr; norm_num
      _ ≤ ((4/3:ℝ)^(2*a)) * 2^(2*a) := by gcongr; norm_num
      _ = ((4/3:ℝ)*2)^(2*a) := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hi : Real.exp ↑(2*a : ℕ) ≤ (2:ℝ)^(3*a) := by
    rw [← Real.exp_one_pow, pow_mul,pow_mul]
    have e := Real.exp_pos 1
    have u := Real.exp_one_lt_d9
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
  have t : Real.exp (-↑(2*a : ℕ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg _))
  have b : (1:ℝ) ≤ 2^(2*a) := one_le_pow₀ (by norm_num)
  have l : (2:ℝ)^(2*a) < Real.sinh ↑(2*a : ℕ) := by rw [Real.sinh_eq]; linarith
  have h : Real.sinh ↑(2*a : ℕ) + 1 < (2:ℝ)^(3*a) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-↑(2*a : ℕ))]
  unfold rounded
  constructor
  · exact_mod_cast l.trans_le (Nat.le_ceil _)
  · exact_mod_cast (Nat.ceil_lt_add_one (by linarith [show (0:ℝ) ≤ 2^(2*a) by positivity] :
      0 ≤ Real.sinh ↑(2*a : ℕ))).trans h

set_option exponentiation.threshold 4096

theorem radius :
    2^(10^35 : ℕ) < rounded (10^35) ∧ rounded (10^35) < 2^(3*(5*10^34) : ℕ) := by
  have h := rounding (5*10^34) (by decide)
  rw [show 2*(5*10^34 : ℕ) = 10^35 by decide] at h
  exact h

def c (f : ℕ) := 10^1018 * f
def m (f : ℕ) := 3 * c f + 12
local notation "C₀" => (2^(10^20 : ℕ) : ℕ)
local notation "C₁" => (2^(10^34 : ℕ) : ℕ)
def A (f : ℕ) := 10^6 * (c f + 10) * C₀
def V (f : ℕ) := A f + 10^35 + 10^31 + c f + 10^1010
def L (f : ℕ) := 10^120 * 2^(2*m f) * V f ^ 2
def invEps (f : ℕ) := 10^1010 * L f
def U (f : ℕ) := C₁ * invEps f
def P (f : ℕ) := 10^6 * C₀ * f * invEps f ^ 2 + c f
def R (f : ℕ) := c f * C₀
def n (f : ℕ) := 4 * R f + m f + c f + 2
def blocks (f : ℕ) := 2^(m f) * V f ^ 2

theorem length_pos (f : ℕ) : 0 < L f := by unfold L V; positivity

theorem width (f : ℕ) : 10^20 ≤ (invEps f : ℝ) := by
  exact_mod_cast (show (10:ℕ)^20 ≤ invEps f from
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 20 ≤ 1010)).trans
      (Nat.le_mul_of_pos_right _ (length_pos f)))

theorem pow_lower (a : ℕ) (h : 7 ≤ a) : 128 ≤ 2^a :=
  Nat.pow_le_pow_right (n := 2) (by decide) h

theorem C₀_big : 128 ≤ C₀ := pow_lower _ (by decide)

theorem count (x z : ℕ) (hx : 12 ≤ x) (hz : 128 ≤ z) :
    20*x < 4*(x*z) ∧ 4*(x*z)+(3*x+12)+x+2 < 8*(x*z) := by
  have h := Nat.mul_le_mul_left x hz
  omega

theorem upper (f t : ℕ) (hf : f < 2^t) :
    c f ≤ 2^(4072 + t) := by
  have h : (10:ℕ)^1018 ≤ 2^4072 := by
    rw [show 4072 = 4*1018 by decide,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [Nat.pow_add]
  exact Nat.mul_le_mul h hf.le

theorem low (f : ℕ) (hf : 2^(10^35 : ℕ) < f) : 10^1018 ≤ c f :=
  Nat.le_mul_of_pos_right _ (lt_of_le_of_lt (Nat.zero_le _) hf)

theorem tiny (f : ℕ) (hf : 2^(10^35 : ℕ) < f) (i : ℕ) (hi : i ≤ 1018) :
    10^i ≤ c f := (Nat.pow_le_pow_right (by decide) hi).trans (low f hf)

theorem large (f : ℕ) (hf : 2^(10^35 : ℕ) < f) : 12 ≤ c f :=
  (show 12 ≤ (10:ℕ)^2 by decide).trans (tiny f hf 2 (by decide))

theorem multiply (a b t : ℕ) (h : 3+(a+b) ≤ t) : 8*(2^a*2^b) ≤ 2^t := by
  rw [← Nat.pow_add,show 8 = (2:ℕ)^3 by decide,← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem index_aux (x a b t : ℕ) (hx : 12 ≤ x) (hz : 128 ≤ 2^b) (hu : x ≤ 2^a)
    (h : 3+(a+b) ≤ t) : 4*(x*2^b)+(3*x+12)+x+2 < 2^t :=
  (count x _ hx hz).2.trans_le ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hu)).trans
    (multiply a b t h))

theorem index_lt (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : n f < 2^(10^36 : ℕ) := by
  unfold n m R
  exact
  index_aux (c f) _ (10^20) (10^36) (large f hf) C₀_big (upper f _ ht) (by decide)

end Engel.Bounds
