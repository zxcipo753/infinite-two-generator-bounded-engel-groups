module

public import Engel.Scale

@[expose] public section

namespace Engel.Bounds
set_option exponentiation.threshold 4096

/-- A coarse polynomial comparison which is independent of the chosen radius. -/
theorem logarithm_budget (x : ℕ) (hx : 1000 ≤ x) :
    ∃ b : ℕ, x ≤ 2^b ∧ 7*b+30 < x := by
  let b := x/10-4
  have eq : x/10 = 4+b := by unfold b; omega
  refine ⟨x/10,?_,by omega⟩
  rw [eq,Nat.pow_add]
  have := Nat.lt_two_pow_self (n := b)
  norm_num
  omega

theorem variable_cost (c z y r t v : ℕ)
    (big : 2*10^6 ≤ c) (hz : z < c) (hy : y ≤ c)
    (hr : r ≤ c) (ht : t ≤ c) (hv : v ≤ c) (sz : 10^120 ≤ c) :
    let a := 10^6 * (c+10) * z
    let l := 10^120 * 2^(2*(3*c+12)) * (a+r+t+c+v)^2
    3*c+12 ≤ 4*c ∧ a < c^3 ∧ y*(v*l) < 2^(9*c) := by
  intro a l
  have aa : 10^6 * (c+10) ≤ c*c := by
    calc
      _ ≤ 10^6*(2*c) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*10^6*c := by ring
      _ ≤ c*c := Nat.mul_le_mul_right _ big
  have lt : a < c^3 := by
    rw [show c^3 = c*c*c by ring]
    exact Nat.mul_lt_mul_of_le_of_lt aa hz (Nat.mul_pos (by omega) (by omega))
  refine ⟨by omega,lt,?_⟩
  obtain ⟨b,hb,room⟩ := logarithm_budget c (by omega)
  have aux : a ≤ c*(c+10)*c :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega : 10^6 ≤ c)) hz.le
  have ll : l < 2^(7*c) := length_aux c b a r t v _ (by omega) hb room aux hr ht hv sz
  exact bump c y _ 8 hy (bump c v l 7 hv ll)

/-- First choose an integral hyperbolicity bound, then a radius, then the
reciprocal of the small parameter. Both input margins may be arbitrary. -/
theorem qualitative (Dmin Rmin δ Δ : ℝ) (hd : 0 < δ) (ho : 0 < Δ) :
    ∃ D : ℕ, 10^8 ≤ D ∧ Dmin ≤ D ∧
    let b := 10^7*D
    let s := 10^7*(10^5*b)
    let t := 10^4*s
    let w := 100*s
    let z := 2^(100000*b)
    let y := 2^(100000*w)
    ∃ r : ℕ, 10^6*w ≤ r ∧ Rmin ≤ r ∧
    ∃ v : ℕ, 10^1010 ≤ v ∧ (D:ℝ)/v < δ ∧ (2000:ℝ)/v < Δ ∧
    let c := 10^8 * rounded r * v
    let a := 10^6 * (c+10) * z
    let l := 10^120 * 2^(2*(3*c+12)) * (a+r+t+c+v)^2
    3*c+12 ≤ 4*c ∧ a < c^3 ∧ y*(v*l) < 2^(9*c) := by
  let D := 10^8 + ⌈Dmin⌉₊
  refine ⟨D,Nat.le_add_right _ _,(Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _)),?_⟩
  intro b s t w z y
  let m := 10^6*w + ⌈Rmin⌉₊ + t + y + z + 5
  let r := 2*m
  have yz : 0 ≤ y ∧ 0 ≤ z := ⟨Nat.zero_le _, Nat.zero_le _⟩
  obtain ⟨yp,zp⟩ := yz
  have wle : 10^6*w ≤ r := by unfold r m; omega
  have rle : ⌈Rmin⌉₊ ≤ r := by unfold r m; omega
  refine ⟨r,wle,(Nat.le_ceil _).trans (Nat.cast_le.mpr rle),?_⟩
  obtain ⟨v,hv⟩ := exists_nat_gt (max ((D:ℝ)/δ) (2000/Δ))
  let k := 10^1010+v
  have vle : (v:ℝ) ≤ k := Nat.cast_le.mpr (Nat.le_add_left _ _)
  have kp : 0 < (k:ℝ) := by unfold k; positivity
  obtain ⟨a,e⟩ := max_lt_iff.mp (hv.trans_le vle)
  refine ⟨k,Nat.le_add_right _ _,(div_lt_iff₀ kp).mpr ?_,(div_lt_iff₀ kp).mpr ?_,?_⟩
  · rw [mul_comm]; exact (div_lt_iff₀ hd).mp a
  · rw [mul_comm]; exact (div_lt_iff₀ ho).mp e
  intro c
  have fr : r < rounded r :=
    (Nat.lt_two_pow_self (n := r)).trans (rounding m (by unfold m; omega)).1
  have kk : 10^1010 ≤ k := Nat.le_add_right _ _
  have ck : k ≤ c := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (by omega))
  have rc : r < c := fr.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 10^8)).trans
    (Nat.le_mul_of_pos_right _ (by omega)))
  apply variable_cost
  · omega
  · unfold r m at rc; omega
  · unfold r m at rc; omega
  · exact rc.le
  · unfold r m at rc; omega
  · exact ck
  exact (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 120 ≤ 1010)).trans (kk.trans ck)

end Engel.Bounds
