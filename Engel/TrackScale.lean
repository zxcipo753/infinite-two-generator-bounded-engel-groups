module

public import Engel.TrackKernel

@[expose] public section

namespace Engel.Cayley
open FreeGroup

open Bounds Real
set_option exponentiation.threshold 4096

theorem many_blocks (u : ℕ) : 0 < blocks u := by unfold blocks Bounds.V; positivity

theorem block_scale (u : ℕ) :
    (100*blocks u:ℝ)*unit ≤ L u ∧ (c u:ℝ)*(L u:ℝ) ≤ (blocks u:ℝ)^2 := by
  have k : 1 ≤ (2:ℝ)^m u := one_le_pow₀ (by norm_num)
  have x : (c u:ℝ) ≤ Bounds.V u := by exact_mod_cast (show c u ≤ Bounds.V u by unfold Bounds.V; omega)
  have y : (10:ℝ)^120 ≤ Bounds.V u := by
    exact_mod_cast ((Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 120 ≤ 1010)).trans
      (show 10^1010 ≤ Bounds.V u by unfold Bounds.V; omega))
  have e : (c u:ℝ)*10^120 ≤ (Bounds.V u:ℝ)^2 := by
    rw [sq]; exact mul_le_mul x y (by positivity) (by positivity)
  have f := mul_le_mul_of_nonneg_right e
    (by positivity : 0 ≤ ((2:ℝ)^m u)^2 * (Bounds.V u:ℝ)^2)
  have l := mul_le_mul_of_nonneg_right k
    (by positivity : 0 ≤ (2:ℝ)^m u * (Bounds.V u:ℝ)^2)
  unfold blocks unit L
  rw [two_mul (m u),pow_add]
  push_cast
  constructor <;> linarith [show 0 ≤ (2:ℝ)^m u * (Bounds.V u:ℝ)^2 by positivity]

theorem period_margin (i : Bool) (u : ℕ) (rounding : sinh (10^35) ≤ (u:ℝ)) :
    (invEps u:ℝ)*(10*π*sinh (10^35)) ≤ period i (blocks u) := by
  have p : 0 < (L u:ℝ) := by exact_mod_cast length_pos u
  refine (coset_scale u (c u) rounding le_rfl (show (L u:ℝ) < 2*(L u:ℝ) by linarith)).trans
    ((block_scale u).2.trans ?_)
  rw [period,tape_length,unit]
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (blocks u),sq_nonneg (blocks u:ℝ)]

theorem initial_margin (u : ℕ) : (100*blocks u:ℝ)*unit/(invEps u:ℝ) ≤ 1/10^1000 := by
  have k := (cancellation_margins u).2
  rw [Stage.padded_eq] at k
  exact le_trans (div_le_div_of_nonneg_right
    (by linarith [(block_scale u).1,Nat.cast_nonneg (α := ℝ) (L u)]) (Nat.cast_nonneg _)) k

end Engel.Cayley
