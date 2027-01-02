module

public import Engel.Limit

@[expose] public section

/-! Section 2.3. All inverse scales used below are integers. Keep
the largest powers symbolic, using monotonicity on the exponents. -/
namespace Engel.Parameters

set_option exponentiation.threshold 4096

variable (rho : ℕ)
def c (rho : ℕ) : ℕ := 10^1018 * 2^(2*rho)
def m (rho : ℕ) : ℕ := 3*(c rho)+12
def n (rho : ℕ) : ℕ := 10*(c rho)^4 + (m rho) + (c rho) + 5
local notation "C₀" => (2^(10^20 : ℕ) : ℕ)
local notation "C₁" => (2^(10^34 : ℕ) : ℕ)
def A (rho : ℕ) : ℕ := 10^6*((c rho)+10)*C₀
def L (rho : ℕ) : ℕ := 10^120 * 2^(10*(m rho)) * ((A rho)+rho+10^31+(c rho)+10^1010)^2
def invEps (rho : ℕ) : ℕ := 10^1010 * (L rho)
def U₀ (rho : ℕ) : ℕ := C₁ * (invEps rho)
def P (rho : ℕ) : ℕ := 10^6 * C₀ * 4^rho * (invEps rho)^2 + (c rho)

theorem lower_c : 10^1018 ≤ (c rho) :=
  Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)

theorem upper_c : (c rho) ≤ 2^(4072+2*rho) := by
  have h : (10:ℕ)^1018 ≤ 2^4072 := by
    rw [show 4072 = 4*1018 by decide,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_right _ h

theorem index_aux (x b e : ℕ) (lo : 12 ≤ x) (hi : x ≤ 2^b)
    (hb : 7 + b*4 < e) :
    10*x^4 + (3*x+12) + x + 5 < 2^e ∧ 106*x < 2^e := by
  have h : 128*x^4 < 2^e := by
    calc
      _ ≤ 128*(2^b)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _)
      _ = 2^(7+b*4) := by rw [Nat.pow_add, Nat.pow_mul]
      _ < 2^e := Nat.pow_lt_pow_right (by decide) hb
  have he := Nat.le_self_pow (show 4 ≠ 0 by decide) x
  constructor <;> omega

theorem large : 12 ≤ (c rho) :=
  (show 12 ≤ (10:ℕ)^1018 from le_trans (by decide : 12 ≤ (10:ℕ)^2)
    (Nat.pow_le_pow_right (by decide) (by decide))).trans (lower_c rho)

theorem index (e : ℕ) (he : 7 + (4072+2*rho)*4 < e) : (n rho) < 2^e ∧ 106*(c rho) < 2^e :=
  index_aux (c rho) _ e (large rho) (upper_c rho) he

theorem factor (i : ℕ) (hi : i ≤ 1018) : 10^i ≤ (c rho) :=
  (Nat.pow_le_pow_right (by decide) hi).trans (lower_c rho)

theorem scale (i : ℕ) (hi : i ≤ 2*rho) : 2^i ≤ (c rho) :=
  (Nat.pow_le_pow_right (by decide) hi).trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))

theorem C₀_le (hs : 10^20 ≤ 2*rho) : C₀ ≤ (c rho) := (scale rho) _ hs
theorem C₁_le (hs : 10^34 ≤ 2*rho) : C₁ ≤ (c rho) := (scale rho) _ hs

theorem length_aux (x a r t v b : ℕ) (hx : 12 ≤ x) (ha : a ≤ x*(x+10)*x)
    (hr : r ≤ x) (ht : t ≤ x) (hv : v ≤ x) (hb : b ≤ x) :
    b * 2^(10*(3*x+12)) * (a+r+t+x+v)^2 ≤ 2^(50*x) := by
  have hx' : x ≤ 2^x := Nat.lt_two_pow_self.le
  have h₁ : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have h₂ : x*(x+10)*x ≤ 2*x^3 := by
    calc
      _ ≤ x*(2*x)*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have sum : a+r+t+x+v ≤ 2^(4*x) := by
    calc
      _ ≤ 6*x^3 := by omega
      _ ≤ 2^x*(2^x)^3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hx' _)
      _ = 2^(4*x) := by rw [← Nat.pow_mul, ← Nat.pow_add, show x+x*3=4*x by omega]
  calc
    _ ≤ 2^x * 2^(10*(3*x+12)) * (2^(4*x))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (hb.trans hx')) (Nat.pow_le_pow_left sum 2)
    _ = 2^(x+10*(3*x+12)+4*x*2) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem length_bound (hs : 10^20 ≤ 2*rho) (hr : rho ≤ 10^1018) : (L rho) ≤ 2^(50*(c rho)) :=
  length_aux (c rho) (A rho) rho (10^31) (10^1010) (10^120) (large rho)
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (factor rho _ (by decide))) (C₀_le rho hs))
    (hr.trans (lower_c rho)) (factor rho _ (by decide)) (factor rho _ (by decide)) (factor rho _ (by decide))

theorem eps_bound (hs : 10^20 ≤ 2*rho) (hr : rho ≤ 10^1018) : (invEps rho) ≤ 2^(51*(c rho)) := by
  have h := Nat.mul_le_mul ((factor rho 1010 (by decide)).trans Nat.lt_two_pow_self.le) (length_bound rho hs hr)
  rw [← Nat.pow_add, show (c rho)+50*(c rho)=51*(c rho) from by ring] at h
  exact h

theorem energy_bound (hs : 10^20 ≤ 2*rho) (hr : rho ≤ 10^1018) (hs1 : 10^34 ≤ 2*rho) : (U₀ rho) ≤ 2^(52*(c rho)) := by
  have h := Nat.mul_le_mul ((C₁_le rho hs1).trans Nat.lt_two_pow_self.le) (eps_bound rho hs hr)
  rw [← Nat.pow_add, show (c rho)+51*(c rho)=52*(c rho) from by ring] at h
  exact h

theorem threshold_aux (x a b r v : ℕ) (hx : 12 ≤ x) (ha : a ≤ x) (hb : b ≤ x)
    (hr : r ≤ x) (hv : v ≤ 2^(51*x)) : a*b*r*v^2+x ≤ 2^(106*x) := by
  have ht : x ≤ 2^x := Nat.lt_two_pow_self.le
  have h : a*b*r*v^2 ≤ 2^(105*x) := by
    calc
      _ ≤ 2^x * 2^x * 2^x * (2^(51*x))^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ha.trans ht) (hb.trans ht)) (hr.trans ht))
          (Nat.pow_le_pow_left hv _)
      _ = _ := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
          show x+x+x+51*x*2=105*x by omega]
  calc
    _ ≤ 2^(105*x) + 2^(105*x) :=
      Nat.add_le_add h (ht.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = 2^(105*x+1) := by rw [pow_succ, mul_two]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem threshold (e : ℕ) (hs : 10^20 ≤ 2*rho) (hr : rho ≤ 10^1018)
    (he : 7 + (4072+2*rho)*4 < e) : (P rho) < 2^(2^e : ℕ) := by
  have h : 4^rho ≤ (c rho) := by
    have h := (scale rho) (2*rho) le_rfl
    rw [Nat.pow_mul] at h
    exact h
  exact (threshold_aux (c rho) _ _ _ _ (large rho) (factor rho 6 (by decide)) (C₀_le rho hs) h (eps_bound rho hs hr)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (index rho e he).2)

theorem comparison :
    n (10^35) < 2^(10^36 : ℕ) ∧ P (10^35) < 2^(2^(10^36 : ℕ) : ℕ) :=
  ⟨(index (10^35) (10^36) (by decide)).1,
   threshold (10^35) (10^36) (by decide) (Nat.pow_le_pow_right (by decide) (by decide)) (by decide)⟩

local notation "N★" => (2^(10^36 : ℕ) : ℕ)

theorem explicit_reduction {p : ℕ} (hp : p.Prime) (big : 2^N★ < p)
    (construct : P (10^35) < p → ∃ d : Scales, d.n = n (10^35) ∧ Nonempty (Tower d p))
    (wilson : WilsonFG N★) :
    Infinite (B N★ p) ∧ Monoid.exponent (B N★ p) = p ∧
    (OrderClasses (B N★ p) p).Infinite ∧ SimpleSection (B N★ p) N★ p := by
  have aux (r N b : ℕ) (hb : 2^b < p) (hn : N < b) (ht : r < 2^b)
      (hc : r < p → ∃ d : Scales, d.n = N ∧ Nonempty (Tower d p)) (hw : WilsonFG b) :
      Infinite (B b p) ∧ Monoid.exponent (B b p) = p ∧
      (OrderClasses (B b p) p).Infinite ∧ SimpleSection (B b p) b p := by
    obtain ⟨d,h,⟨s⟩⟩ := hc (ht.trans hb)
    exact s.main_reduction hp (h.le.trans hn.le) hw
  exact aux _ _ N★ big comparison.1 comparison.2 construct wilson

end Engel.Parameters
