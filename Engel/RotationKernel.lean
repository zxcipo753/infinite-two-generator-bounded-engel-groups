module

public import Engel.ConeFamily

@[expose] public section

namespace Engel.Cone.Family
open Subgroup
variable {Y : Stage} {L ρ D : ℝ} {P : Family Y L ρ}
    (dev : P.Development D)

namespace Development
include dev

theorem product_move (g : Y.G) (hg : g ∈ P.J) (ne : g ≠ 1) (out : ∀ W, g ∉ P.N W)
    (p : P.V) : ρ/5 ≤ glued p (rotate P.strong P.inv g p) := by
  obtain ⟨_,_,_,_,lo,⟨r⟩⟩ := dev.rows g hg ne out
  exact lo.trans (r.travel dev.delta dev.hyperbolic p)

theorem displacement (p : P.V) (t : ℝ) (away : ∀ W, t ≤ glued p (.apex W))
    (g : Y.G) (hg : g ∈ P.J) (ne : g ≠ 1) :
    min (2*t) (ρ/5) ≤ glued p (rotate P.strong P.inv g p) := by
  by_cases h : ∃ W, g ∈ P.N W
  · obtain ⟨W,hw⟩ := h
    have lo := away W
    rw [glued_symm P.radius (pieces_laws P.strong)] at lo
    exact (min_le_min_right _ (mul_le_mul_of_nonneg_left lo (by norm_num : (0:ℝ) ≤ 2))).trans
      (rotation_bound P.inv P.radius P.seg P.iso dev.small dev.hyperbolic W g
        (P.fix W g hw) (P.move W g hw ne) p)
  exact (min_le_right _ _).trans (dev.product_move g hg ne (not_exists.mp h) p)

/-- At a fixed apex one can exclude rotations about all other
apices. Displacement away from the apex set alone would not suffice. -/
theorem intersection (W : P.Index) : P.E W ⊓ P.J = P.N W := by
  refine le_antisymm ?_ (le_inf (P.kernel_le W) (P.local_le W))
  intro g hg
  by_cases ne : g = 1
  · rw [ne]; exact (P.N W).one_mem
  have e := (fixes_apex (ρ := ρ) P.strong P.inv W g).mpr ((P.mem_E W g).mp hg.1)
  have zero : glued (ρ := ρ) (.apex W) (rotate P.strong P.inv g (.apex W)) ≤ 0 := by
    rw [e]
    exact Walk.upper P.radius .start
  have hp := P.radius
  by_cases a : ∃ U, g ∈ P.N U
  · obtain ⟨U,hu⟩ := a
    by_cases eq : W = U
    · rwa [eq]
    have b := rotation_bound P.inv P.radius P.seg P.iso dev.small dev.hyperbolic U g
      (P.fix U g hu) (P.move U g hu ne) (.apex W)
    have gap := separated P.radius (pieces_laws P.strong) (pieces_nonempty P.strong) eq
    exact False.elim ((lt_min (by linarith : 0 < 2*glued (ρ := ρ) (.apex U) (.apex W))
      (by linarith : 0 < ρ/5)).not_ge (b.trans zero))
  have low := dev.product_move g hg.2 ne (not_exists.mp a) (.apex W)
  linarith

end Development
end Engel.Cone.Family
