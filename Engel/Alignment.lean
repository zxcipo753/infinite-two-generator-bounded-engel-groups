module

public import Engel.Edge
public import Engel.Marked

@[expose] public section

namespace Engel.Alignment

/-- The odd-part sign rule on all positions at which the first
grid has a defined turn. For d a power of two the two residue
classes are exactly d times an odd integer of sign + and -. -/
def Signs (σ : ℤ → ℤ) : Prop :=
  ∀ d : ℤ, (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 ∨ d = 64) →
    ∀ z : ℤ, (z % (4*d) = d → σ z = 1) ∧ (z % (4*d) = 3*d → σ z = -1)

/-- Equation (21) forces alignment. Only the first 32 comparisons
are used, including when the second grid spacing is doubled. -/
theorem phase (σ : ℤ → ℤ) (signs : Signs σ) (q v n : ℤ) (hn : n = 128 ∨ n = 256)
    (compare : ∀ j : ℤ, 1 ≤ j → j ≤ 2*n → ¬ n ∣ j → ¬ 128 ∣ j+q →
      σ j = v * σ (j+q)) : 128 ∣ q := by
  have test (j : ℤ) (a : 1 ≤ j) (b : j ≤ 32) (c : ¬ 128 ∣ j+q) :
      σ j = v * σ (j+q) := by
    rcases hn with rfl|rfl <;> exact compare _ a (by omega) (by omega) c
  clear compare
  by_cases h1 : q % 4 = 1
  · have l := test 1 (by omega) (by omega) (by omega)
    have r := test 5 (by omega) (by omega) (by omega)
    rw [(signs 1 (by decide) 1).1 (by decide)] at l
    rw [(signs 1 (by decide) 5).1 (by decide)] at r
    rcases (show (1+q) % 8 = 2 ∨ (1+q) % 8 = 6 by omega) with t|t
    · rw [(signs 2 (by decide) (1+q)).1 t] at l
      rw [(signs 2 (by decide) (5+q)).2 (by omega)] at r
      simp only [mul_one,mul_neg] at l r
      omega
    rw [(signs 2 (by decide) (1+q)).2 t] at l
    rw [(signs 2 (by decide) (5+q)).1 (by omega)] at r
    simp only [mul_one,mul_neg] at l r
    omega
  by_cases h3 : q % 4 = 3
  · have l := test 3 (by omega) (by omega) (by omega)
    have r := test 7 (by omega) (by omega) (by omega)
    rw [(signs 1 (by decide) 3).2 (by decide)] at l
    rw [(signs 1 (by decide) 7).2 (by decide)] at r
    rcases (show (3+q) % 8 = 2 ∨ (3+q) % 8 = 6 by omega) with t|t
    · rw [(signs 2 (by decide) (3+q)).1 t] at l
      rw [(signs 2 (by decide) (7+q)).2 (by omega)] at r
      simp only [mul_one,mul_neg] at l r
      omega
    rw [(signs 2 (by decide) (3+q)).2 t] at l
    rw [(signs 2 (by decide) (7+q)).1 (by omega)] at r
    simp only [mul_one,mul_neg] at l r
    omega
  by_cases h2 : q % 8 = 2
  · have l := test 2 (by omega) (by omega) (by omega)
    have r := test 10 (by omega) (by omega) (by omega)
    rw [(signs 2 (by decide) 2).1 (by decide)] at l
    rw [(signs 2 (by decide) 10).1 (by decide)] at r
    rcases (show (2+q) % 16 = 4 ∨ (2+q) % 16 = 12 by omega) with t|t
    · rw [(signs 4 (by decide) (2+q)).1 t] at l
      rw [(signs 4 (by decide) (10+q)).2 (by omega)] at r
      simp only [mul_one,mul_neg] at l r
      omega
    rw [(signs 4 (by decide) (2+q)).2 t] at l
    rw [(signs 4 (by decide) (10+q)).1 (by omega)] at r
    simp only [mul_one,mul_neg] at l r
    omega
  by_cases h6 : q % 8 = 6
  · have l := test 6 (by omega) (by omega) (by omega)
    have r := test 14 (by omega) (by omega) (by omega)
    rw [(signs 2 (by decide) 6).2 (by decide)] at l
    rw [(signs 2 (by decide) 14).2 (by decide)] at r
    rcases (show (6+q) % 16 = 4 ∨ (6+q) % 16 = 12 by omega) with t|t
    · rw [(signs 4 (by decide) (6+q)).1 t] at l
      rw [(signs 4 (by decide) (14+q)).2 (by omega)] at r
      simp only [mul_one,mul_neg] at l r
      omega
    rw [(signs 4 (by decide) (6+q)).2 t] at l
    rw [(signs 4 (by decide) (14+q)).1 (by omega)] at r
    simp only [mul_one,mul_neg] at l r
    omega
  have hv := test 1 (by omega) (by omega) (by omega)
  rw [(signs 1 (by decide) 1).1 (by decide),(signs 1 (by decide) (1+q)).1 (by omega),mul_one] at hv
  subst v
  by_cases t2 : q % 8 = 4
  · have e := test 2 (by omega) (by omega) (by omega)
    rw [(signs 2 (by decide) 2).1 (by decide),
      (signs 2 (by decide) (2+q)).2 (by omega)] at e
    norm_num at e
  by_cases t4 : q % 16 = 8
  · have e := test 4 (by omega) (by omega) (by omega)
    rw [(signs 4 (by decide) 4).1 (by decide),
      (signs 4 (by decide) (4+q)).2 (by omega)] at e
    norm_num at e
  by_cases t8 : q % 32 = 16
  · have e := test 8 (by omega) (by omega) (by omega)
    rw [(signs 8 (by decide) 8).1 (by decide),
      (signs 8 (by decide) (8+q)).2 (by omega)] at e
    norm_num at e
  by_cases t16 : q % 64 = 32
  · have e := test 16 (by omega) (by omega) (by omega)
    rw [(signs 16 (by decide) 16).1 (by decide),
      (signs 16 (by decide) (16+q)).2 (by omega)] at e
    norm_num at e
  by_cases t32 : q % 128 = 64
  · have e := test 32 (by omega) (by omega) (by omega)
    rw [(signs 32 (by decide) 32).1 (by decide),
      (signs 32 (by decide) (32+q)).2 (by omega)] at e
    norm_num at e
  omega

theorem grid {i j : ℕ} (hi : i ≤ 500) {x y R : ℝ} (hr : 0 < R)
    (large : 2*10^9*R < x) (ord : x ≤ y)
    (a : |128*y-i*x| ≤ 2*10^6*R) (b : |128*x-j*y| ≤ 2*10^6*R)
    (hj : j ≤ 500) : i*j = 128^2 ∧ (i = 128 ∨ i = 256) := by
  have jp : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have jh : (j:ℝ) ≤ 500 := by exact_mod_cast hj
  obtain ⟨l,u⟩ := abs_le.mp a
  obtain ⟨l',u'⟩ := abs_le.mp b
  have e : i*j = 128^2 := by
    have h₁ := mul_le_mul_of_nonneg_left l jp
    have h₂ := mul_le_mul_of_nonneg_left u jp
    have h₃ := mul_le_mul_of_nonneg_right jh hr.le
    have hp : 0 < x := by linarith
    rcases lt_trichotomy (i*j) (128^2) with h|h|h
    · have lt : (i:ℝ)*j ≤ 16383 := by exact_mod_cast (show i*j ≤ 16383 by omega)
      linarith [mul_le_mul_of_nonneg_right lt hp.le]
    · exact h
    have gt : (16385:ℝ) ≤ i*j := by exact_mod_cast (show 16385 ≤ i*j by omega)
    linarith [mul_le_mul_of_nonneg_right gt hp.le]
  have lo : 128 ≤ i := by
    by_contra! hn
    have h : (i:ℝ) ≤ 127 := by exact_mod_cast (show i ≤ 127 by omega)
    linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ x by linarith)]
  refine ⟨e,?_⟩
  obtain ⟨k,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two (m := 14)).mp
    (show i ∣ 2^14 from ⟨j,e.symm⟩)
  have hk : 6 < k := by
    by_contra! h
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega
  have hk' : k < 9 := by
    by_contra! h
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) h
    omega
  interval_cases k <;> decide

theorem length_ratio {x y R a b : ℝ} (hr : 0 < R) (large : 2*10^9*R < x)
    (double : |y-2*x| ≤ 2*10^4*R)
    (small : a ≤ 2*(x+R)) (big : 2*(y-R) ≤ b) : 3/2*a < b := by
  linarith [(abs_le.mp double).1]

end Engel.Alignment
