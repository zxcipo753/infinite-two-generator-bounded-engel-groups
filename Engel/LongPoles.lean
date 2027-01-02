module

public import Engel.PoleMap
public import Engel.SyllablePath
public import Engel.PairCandidates

@[expose] public section

namespace Engel.Stage
open Subgroup Factors NC Bounds

variable {Y : Stage} {u : ℕ} {a b : Y.G} {x y l r : Y.X} {σ : Size}

noncomputable def nominal (u : ℕ) (x y : Y.X) : ℝ := 2^(m u)*dist x y

theorem longWord (u : ℕ) (a b : Y.G) :
    W a b (m u) = W a b (m u-1)*a*(W a b (m u-1))⁻¹ := by
  conv_lhs => rw [show m u = m u-1+1 by unfold m; omega,W]

namespace Bridge
variable (h : Y.Bridge u a b x y l r) (geo : Geometry Y) (ret : Y.PairData u σ)
include h geo

theorem nontrivial_left : a ≠ 1 := by
  have t := (h.turns geo).1.2
  rintro rfl
  rw [disp,one_smul,dist_self] at t
  linarith [(h.margins geo.segments).1,(pair_margins u).1]

include ret in
theorem left_order : orderOf a = σ.p :=
  prime_order σ.prime (torsion_power ret.history a h.left) (h.nontrivial_left geo)

theorem allowance : 100*(10:ℝ)^35 ≤ pairError u ∧ pairError u < nominal u x y ∧
    (L u:ℝ) < 2*(nominal u x y - pairError u) := by
  have k : 1 ≤ (2:ℝ)^m u := one_le_pow₀ (by norm_num)
  have big := (pair_margins u).1
  have b := (h.margins geo.segments).1
  have left : unitLength u ≤ dist x y + 10000*10^8 :=
    h.energy.trans (two_points geo.segments h.start h.stop)
  rw [unitLength,div_le_iff₀ (by positivity)] at left
  have ample := mul_le_mul_of_nonneg_left (show (10:ℝ)^70 ≤ dist x y by linarith)
    (show 0 ≤ (2:ℝ)^m u by positivity)
  unfold nominal pairError
  exact ⟨by linarith,by linarith,by linarith⟩

theorem long_length :
    nominal u x y - pairError u/2 ≤ dist x (W a b (m u-1) • x) ∧
    dist x (W a b (m u-1) • x) ≤ nominal u x y + pairError u/2 := by
  have t := (reflected_panel (h.unit geo) (h.turns geo).1 (h.turns geo).2 (m u-1)).2
  rw [Nat.sub_add_cancel (show 1 ≤ m u by unfold m; omega)] at t
  unfold nominal pairError
  constructor <;> linarith [t.1,t.2,show 0 ≤ (2:ℝ)^m u by positivity]

include ret

theorem pole_turns (i : Bool) (z : Cp σ) (ne : z ≠ 1) :
    let w := W a b (m u-1)
    let g := poleMap (h.left_order geo ret) w (inc i z)
    let p := fun j => pole w j • x
    Y.disp g (p i) ≤ 4*10^35 ∧ gp (p (!i)) (g • p (!i)) (p i) ≤ 7*10^35 := by
  let w := W a b (m u-1)
  have t := h.panel geo (m u-1)
  have swing := h.powers geo ret (powerPort (h.left_order geo ret) z)
    ((zpowers a).pow_mem (mem_zpowers _) _) (powerPort_ne _ ne)
  have turn := t.reverse.turn swing
  have rot := swing.conj w
  have turn' := t.turn rot
  cases i
  · simpa [poleMap_inc,pole,w] using And.intro swing.1 turn.2
  · simpa [poleMap_inc,pole,w] using And.intro rot.1 turn'.2

noncomputable def poles (h : Y.Bridge u a b x y l r) (geo : Geometry Y)
    (ret : Y.PairData u σ) :
    TwoPoles Y (Cp σ) (10^8) (10^35) (nominal u x y) (pairError u) where
  p i := pole (W a b (m u-1)) i • x
  f := poleMap (h.left_order geo ret) (W a b (m u-1))
  hyp := geo.hyperbolic
  delta := by norm_num
  scale := by norm_num
  allowance := (h.allowance geo).1
  gap := (h.allowance geo).2.1
  edge := by
    intro i
    cases i
    · simpa [pole] using h.long_length geo
    · simpa [pole,dist_comm _ x] using h.long_length geo
  jump i z ne := (h.pole_turns geo ret i z ne).1
  turn i z ne := (h.pole_turns geo ret i z ne).2

theorem pole_range : (h.poles geo ret).f.range = Y.pairSpan (m u) a b := by
  rw [pairSpan,longWord]; exact poleMap_range _ _

theorem free_product : ∃ f : PairFree σ →* Y.G, Function.Injective f ∧
    f (inc false (.ofAdd 1)) = a ∧ f (inc true (.ofAdd 1)) = W a b (m u) ∧
    f.range = Y.pairSpan (m u) a b := by
  obtain ⟨c,d⟩ := poleMap_generators (h.left_order geo ret) (W a b (m u-1))
  exact ⟨_,(h.poles geo ret).injective,c,d.trans (longWord _ _ _).symm,h.pole_range geo ret⟩

end Bridge
end Engel.Stage
