module

public import Engel.QuietKernel

@[expose] public section

namespace Engel.Stage
open Bounds Metric Subgroup
variable {Y : Stage} {γ : ℝ → Y.X} {u : ℕ} {σ : NC.Size} {E : Subgroup Y.G}
    {a b : Y.G} {x y l r p q : Y.X} {o t len : ℝ}

theorem scan_scale (u : ℕ) : 10^35 ≤ pairError u ∧ 10^28*pairError u ≤ (L u:ℝ) := by
  obtain ⟨h,k,_⟩ := pair_margins u
  have le : unitLength u ≤ L u := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  unfold pairTest at h k
  constructor <;> linarith

namespace Bridge
variable (h : Y.Bridge u a b x y l r) (geo : Geometry Y) (ret : Y.PairData u σ)

noncomputable def chart (h : Y.Bridge u a b x y l r) (geo : Geometry Y)
    (ruler : Y.Ruler γ len) : Y.FoldChart γ len (10^8) (pairError u) where
  a := a
  b := b
  x := x
  unit := dist x y
  depth := m u-1
  ruler := ruler
  hyp := geo.hyperbolic
  delta := by norm_num
  room := by linarith [(scan_scale u).1]
  segment := geo.segments
  fix := by linarith [(scan_scale u).1,h.start]
  tolerance i hi := by
    have t := (reflected_panel (h.unit geo) (h.turns geo).1 (h.turns geo).2 i).2
    have le : (2:ℝ)^(i+1) ≤ 2^(m u) :=
      pow_le_pow_right₀ (by norm_num) (by unfold m at *; omega)
    unfold pairError
    apply abs_le.mpr
    constructor <;> linarith [t.1,t.2,show 0 ≤ (2:ℝ)^m u by positivity]

include h geo

theorem scan_large : 10^22*pairError u ≤ nominal u x y/4 := by
  obtain ⟨i,j⟩ := scan_scale u
  linarith [(h.allowance geo).2.2]

include ret

theorem marks (ruler : Y.Ruler γ len) (lo : 0 ≤ o-nominal u x y)
    (hi : o+2*nominal u x y ≤ len) (e : (h.poles geo ret).Window γ o) :
    Y.MarkedWindow γ len (pairError u) o (nominal u x y/4) := by
  have depth : m u-5+4 = m u-1 := by unfold m; omega
  refine FoldChart.window_profile (F := h.chart geo ruler) (n := m u-5) depth.le ?_ ?_
    (h.scan_large geo) lo hi e
  · rw [show m u-5+4+1 = m u by unfold m; omega]; rfl
  intro j
  rw [depth]
  rfl

theorem detects (cls : σ.c = c u) (w : Factors.Star (NC.Cp σ)) (j : Bool)
    (edge : (h.poles geo ret).EdgeAt γ t w j) :
    Y.Detects γ (pairError u) (t+nominal u x y) (nominal u x y) (Y.pairGroup u a b l r) := by
  rw [Detects,add_sub_cancel_right]
  intro g m
  have move {s z : Y.X} (near : dist s z ≤ 10*pairError u)
      (bd : Y.disp g z ≤ 10^13*pairError u) : Y.disp g s ≤ pairTest u/2 := by
    unfold pairTest; linarith [disp_base_change g s z,(scan_scale u).1]
  apply (show Y.edgeKernel u a b l r ≤ Y.pairGroup u a b l r from le_sup_left)
  exact h.step_test geo ret cls w j (by rw [dist_self]; norm_num) (by rw [dist_self]; norm_num)
    g ⟨move edge.1 m.1,move edge.2 m.2⟩

end Bridge
end Engel.Stage
