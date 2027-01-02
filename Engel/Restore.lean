module

public import Engel.LengthPassage
public import Engel.DisplacementPassage
public import Engel.GeometricLifting

@[expose] public section

namespace Engel
namespace Bounds

theorem displacement_margin (d C M b : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hc : b ≤ C) (hm : 2 ≤ M) :
    200*b + (10^6*(d+10)*C + 100*(d+12)*(M*C+b))/M ≤ 10^6*(d+10)*C := by
  have hp : 0 < M := by linarith
  have c : 0 ≤ C := hb.trans hc
  have l : C ≤ M*C/2 := by nlinarith
  have dc : d*C ≤ d*M*C/2 := by
    linarith [mul_le_mul_of_nonneg_left l hd]
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left hc hd,mul_le_mul_of_nonneg_left hc hp.le,
    mul_nonneg hd c]

theorem cutoff_value : cutoff (10^15) = ((2^(10^20 : ℕ) : ℕ) : ℝ) := by
  rw [cutoff,Nat.cast_pow,Nat.cast_ofNat,show 100000*(10^15:ℕ) = 10^20 by decide]

theorem cutoff_large : (10:ℝ)^15 ≤ cutoff (10^15) := by
  unfold cutoff
  exact (by norm_num : (10:ℝ)^15 ≤ 2^50).trans (pow_le_pow_right₀ (by norm_num)
    (by decide : 50 ≤ 100000*(10:ℕ)^15))

theorem A_real (u : ℕ) : (A u : ℝ) = 10^6*((c u:ℝ)+10)*cutoff (10^15) := by
  rw [cutoff_value,A,Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow]
  rw [Nat.cast_ofNat]

end Bounds
namespace ConeAction
open Bounds
variable {Y Z : Stage} {f : Y.G →* Z.G} {u p : ℕ}
    (B : ConeAction Y Z f (invEps u) (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

include B in
theorem restore_length (seg : Z.Segments) (hyp : Hyperbolic Z.X (10^8))
    (kill : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 → IsOfFinOrder (f a))
    (g : Z.G) (inf : ¬IsOfFinOrder g) :
    ∃ t, Z.Stable g t ∧ 1/((invEps u:ℝ)*cutoff (10^15)) ≤ t :=
  B.length_passage ((by norm_num : (1:ℝ) ≤ 10^20).trans (width u))
    (by decide) (room (by decide)) seg hyp (by norm_num) (by norm_num) kill g inf

include B in
theorem restore_displacement [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (hist : History (c u) p Y.G) (odd : Odd p)
    (initial : Y.DisplacementBound (10^15) (A u))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8)) :
    Z.DisplacementBound (10^15) (A u) := by
  have hm : 2 ≤ (invEps u:ℝ) := (by norm_num : (2:ℝ) ≤ 10^20).trans (width u)
  have hc := cutoff_large
  have bound := Stage.geometric_displacement (d := (invEps u:ℝ)*cutoff (10^15))
    cover seg hyp (by norm_num) hist odd (by norm_num) (Nat.cast_nonneg _) initial
    (mul_nonneg (Nat.cast_nonneg _) ((by norm_num : (0:ℝ) ≤ 10^15).trans hc))
  have h := B.displacement_passage (by linarith) (b := 10^15) (by decide)
    (room (by decide)) seg' hyp' (by norm_num) bound
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  intro S ne x y mov
  apply (h S ne x y mov).trans
  rw [A_real]
  exact displacement_margin _ _ _ _ (Nat.cast_nonneg _) (by norm_num) hc hm

end ConeAction
end Engel
