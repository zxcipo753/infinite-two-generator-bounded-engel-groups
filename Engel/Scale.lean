module

public import Engel.Radius
public import Engel.IdealEnds
public import Engel.Numerical

@[expose] public section

namespace Engel.Bounds
set_option exponentiation.threshold 4096

local notation "C₀" => (2^(10^20 : ℕ) : ℕ)
local notation "C₁" => (2^(10^34 : ℕ) : ℕ)

theorem length_aux (x b a r t v z : ℕ) (hx : 12 ≤ x) (h : x ≤ 2^b)
    (large : 7*b + 30 < x) (ha : a ≤ x*(x+10)*x)
    (hr : r ≤ x) (ht : t ≤ x) (hv : v ≤ x) (hz : z ≤ x) :
    z * 2^(2*(3*x+12)) * (a+r+t+x+v)^2 < 2^(7*x) := by
  have h₁ : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have h₂ : x*(x+10)*x ≤ 2*x^3 := by
    calc
      _ ≤ x*(2*x)*x := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have sum : a+r+t+x+v ≤ 2^(3+b*3) := by
    calc
      _ ≤ 8*x^3 := by omega
      _ ≤ 8*(2^b)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
      _ = _ := by rw [Nat.pow_add, Nat.pow_mul]
  calc
    _ ≤ 2^b * 2^(2*(3*x+12)) * (2^(3+b*3))^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (hz.trans h)) (Nat.pow_le_pow_left sum _)
    _ = 2^(b+2*(3*x+12)+(3+b*3)*2) := by rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem scale_le (f : ℕ) {t : ℕ} (hf : 2^t < f) (i : ℕ) (hi : i ≤ t) :
    2^i ≤ c f :=
  ((Nat.pow_le_pow_right (by decide) hi).trans hf.le).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))

theorem length (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : L f < 2^(7*c f) :=
  length_aux (c f) _ (A f) (10^35) (10^31) (10^1010) (10^120) (large f hf)
    (upper f _ ht) (lt_of_lt_of_le (by decide) (tiny f hf 39 (by decide)))
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (tiny f hf _ (by decide))) (scale_le f hf _ (by decide)))
    (tiny f hf _ (by decide)) (tiny f hf _ (by decide)) (tiny f hf _ (by decide))
    (tiny f hf _ (by decide))

theorem bump (x a b i : ℕ) (ha : a ≤ x) (hb : b < 2^(i*x)) :
    a*b < 2^((i+1)*x) := by
  rw [Nat.add_mul,one_mul,Nat.add_comm,Nat.pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt (ha.trans Nat.lt_two_pow_self.le) hb (by positivity)

theorem inverse (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : invEps f < 2^(8*c f) :=
  bump _ _ _ 7 (tiny f hf _ (by decide)) (length f hf ht)

theorem energy (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : U f < 2^(9*c f) :=
  bump _ _ _ 8 (scale_le f hf _ (by decide)) (inverse f hf ht)

theorem prime_aux (x a b r v : ℕ) (hx : 12 ≤ x) (ha : a ≤ x) (hb : b ≤ x)
    (hr : r ≤ x) (hv : v < 2^(8*x)) : a*b*r*v^2+x < 2^(20*x) := by
  have ht : x ≤ 2^x := Nat.lt_two_pow_self.le
  have h : a*b*r*v^2 ≤ 2^(19*x) := by
    calc
      _ ≤ 2^x * 2^x * 2^x * (2^(8*x))^2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (ha.trans ht) (hb.trans ht)) (hr.trans ht))
          (Nat.pow_le_pow_left hv.le _)
      _ = _ := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add,
          show x+x+x+8*x*2=19*x by omega]
  calc
    _ ≤ 2^(19*x) + 2^(19*x) :=
      Nat.add_le_add h (ht.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    _ = 2^(19*x+1) := by rw [pow_succ, mul_two]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem threshold (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : P f < 2^(n f) := by
  have h := (count (c f) _ (large f hf) C₀_big).1
  apply (prime_aux (c f) _ _ f _ (large f hf) (tiny f hf 6 (by decide))
    (scale_le f hf (10^20) (by decide)) (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    (inverse f hf ht)).trans_le
  apply Nat.pow_le_pow_right (by decide)
  exact h.le.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _))

theorem growth (x U z : ℕ) (hz : 128 ≤ z) (hu : U < 2^(9*x)) :
    (U : ℝ) < (3/2:ℝ)^(x*z) * 10^27 := by
  have he : 2*(9*x) ≤ x*z := by have := Nat.mul_le_mul_left x hz; omega
  calc
    (U : ℝ) ≤ (2:ℝ)^(9*x) := by exact_mod_cast hu.le
    _ ≤ ((3/2:ℝ)^2)^(9*x) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3/2:ℝ)^(2*(9*x)) := (pow_mul _ _ _).symm
    _ ≤ (3/2:ℝ)^(x*z) := pow_le_pow_right₀ (by norm_num) he
    _ < _ := lt_mul_of_one_lt_right (by positivity) (by norm_num)

theorem gap (m z : ℕ) (hz : 0 < z) :
    3 * 10^27 < ((10^120 * 2^(2*m) * z^2 : ℕ) : ℝ) / 2^m := by
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 2^m)).mpr
  have h : 3 * 10^27 * 2^m < 10^120 * 2^(2*m) * z^2 := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (pow_pos hz 2))
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      (by positivity)
  exact_mod_cast h

theorem L_le (f : ℕ) : L f ≤ U f :=
  (Nat.le_mul_of_pos_left (L f) (show 0 < 10^1010 by positivity)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))

noncomputable def make (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : Scales where
  c := c f
  m := m f
  R := R f
  s := 10^27
  ell := (L f : ℝ) / 2^(m f)
  U := U f
  pos := by norm_num
  gap := gap _ _ (Nat.add_pos_right _ (pow_pos (by decide) _))
  upper := Parameters.upper_aux _ _ _ (L_le f)
  growth_cap := growth _ _ _ C₀_big (energy f hf ht)
  count := Nat.mul_pos ((show 0 < 12 by decide).trans_le (large f hf))
    ((show 0 < 128 by decide).trans_le C₀_big)

noncomputable def F := rounded (10^35)
noncomputable def scales := make F radius.1 radius.2

theorem make_index (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : (make f hf ht).index = n f := rfl

theorem comparison : scales.index = n F ∧ n F < 2^(10^36 : ℕ) ∧ P F < 2^(n F) :=
  ⟨make_index F radius.1 radius.2,index_lt F radius.1 radius.2,threshold F radius.1 radius.2⟩

open Cone

theorem axis {Y : Stage} {D : ℝ} (hyp : Hyperbolic Y.X D)
    (hd : 0 < D) (hs : D ≤ 1/1000) (seg : Cone.Segments Y.X)
    {pieces : Set (Set Y.X)} (h : ∀ C ∈ pieces, Strong D C)
    (w : Y.InputWidth (invEps F)) {t : Y.G} (ht : ¬ IsOfFinOrder t)
    {γ} (axis : Y.AxisLine t γ) (u : Y.X)
    (move : baseDistance (10^35) D pieces h u (t • u) ≤ 300*10^15)
    (p : Y.X) (hp : p ∈ Set.range γ) (near : dist u p = Metric.infDist u (Set.range γ)) :
    baseDistance (10^35) D pieces h u p ≤ 1300*10^15 :=
  Stage.axis_distance hyp hd hs seg (by norm_num) (by norm_num : (1:ℝ) ≤ 10^15) le_rfl h axis
    (Stage.scale_width (width F) w ht axis) u move p hp near

end Engel.Bounds
