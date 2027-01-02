module

public import Engel.ElementaryAxes

@[expose] public section

namespace Engel.Stage
open Cone Filter

/-- Each of the two rays is asymptotic to its image, in the
bounded-distance definition of an ideal endpoint. -/
def fixesEnds (Y : Stage) (γ : ℝ → Y.X) : Subgroup Y.G where
  carrier := {g | ∃ M, ∀ s, Y.disp g (γ s) ≤ M}
  one_mem' := ⟨0,by simp [disp]⟩
  inv_mem' := by
    rintro g ⟨M,h⟩
    exact ⟨M,fun s => (Y.disp_inv g _).trans_le (h s)⟩
  mul_mem' := by
    rintro g h ⟨M,a⟩ ⟨N,b⟩
    exact ⟨M+N,fun s => (Y.disp_mul g h _).trans (add_le_add (a s) (b s))⟩

variable {Y : Stage} {D t : ℝ} {γ : ℝ → Y.X} {g : Y.G}

theorem zero_speed (hyp : Hyperbolic Y.X D) (hd : 0 < D) (l : Line γ)
    (ends : g ∈ Y.fixesEnds γ) (stable : Y.Stable g 0) (s : ℝ) :
    dist (g • γ s) (γ s) ≤ 40*D := by
  obtain ⟨b,mv⟩ := parallel_shift hyp hd l (line_image l g) ends
  have small : |b| ≤ 20*D := by
    have tend := (stable (γ 0)).add_const (20*D)
    rw [zero_add] at tend
    apply ge_of_tendsto tend
    filter_upwards [eventually_ge_atTop 1] with n hn
    have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have d := dist_triangle (γ 0) (g^n • γ 0) (γ (n*b))
    rw [l,zero_sub,abs_neg,abs_mul,abs_of_pos np] at d
    change |b| ≤ dist (γ 0) (g^n • γ 0) / n + 20*D
    rw [← sub_le_iff_le_add,le_div_iff₀ np]
    linarith [iterate_shift mv n]
  apply (dist_triangle _ (γ (s+b)) _).trans
  rw [l,add_sub_cancel_left]
  linarith [mv s]

/-- Equation (4) including zero stable length. A positive translation
is oriented toward its positive orbit endpoint. -/
theorem fixed_ends_translation (hyp : Hyperbolic Y.X D) (hd : 0 < D) (l : Line γ)
    (ends : g ∈ Y.fixesEnds γ) (stable : Y.Stable g t)
    (oriented : 0 < t → Y.AxisLine g γ) (k : ℤ) (s : ℝ) :
    dist (g^k • γ s) (γ (s+k*t)) ≤ 200*D := by
  obtain ⟨u,hu,h⟩ := stable_exists g
  have e := tendsto_nhds_unique (stable Y.base) (h Y.base)
  rcases lt_or_eq_of_le (show 0 ≤ t by linarith) with ht|ht
  · exact axis_translation hyp hd (oriented ht) stable k s
  rw [← ht] at stable ⊢
  have st := stable.zpow k
  rw [mul_zero] at st
  rw [mul_zero,add_zero]
  exact (zero_speed hyp hd l ((Y.fixesEnds γ).zpow_mem ends k) st s).trans (by linarith)

end Engel.Stage
