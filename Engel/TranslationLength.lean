module

public import Engel.OrbitChord
public import Mathlib.Analysis.Subadditive

@[expose] public section

namespace Engel.Stage
open Filter
open scoped Topology
variable {Y : Stage} {g : Y.G} {D t : ℝ}

theorem disp_base_change (g : Y.G) (x y : Y.X) :
    Y.disp g x ≤ Y.disp g y + 2*dist x y := by
  unfold disp
  linarith [dist_triangle x y (g • x),dist_triangle y (g • y) (g • x),
    Y.iso g y x,dist_comm x y]

theorem stable_exists (g : Y.G) : ∃ t : ℝ, 0 ≤ t ∧ Y.Stable g t := by
  let u := fun n : ℕ => Y.disp (g^n) Y.base
  have sub : Subadditive u := by
    intro m n
    unfold u
    rw [pow_add]
    exact Y.disp_mul _ _ _
  have conv := sub.tendsto_lim (by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact div_nonneg dist_nonneg (Nat.cast_nonneg _))
  refine ⟨sub.lim,ge_of_tendsto conv (Eventually.of_forall
    (fun n => div_nonneg dist_nonneg (Nat.cast_nonneg _))),fun x => ?_⟩
  have err := tendsto_const_div_atTop_nhds_zero_nat (2*dist x Y.base)
  have lo := conv.sub err
  have hi := conv.add err
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
  · intro n
    dsimp [u]
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    linarith [disp_base_change (g^n) Y.base x,dist_comm x Y.base]
  intro n
  dsimp [u]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (disp_base_change _ _ _) (Nat.cast_nonneg _)

theorem Stable.pow (h : Y.Stable g t) (k : ℕ) : Y.Stable (g^k) (k*t) := by
  by_cases z : k = 0
  · subst k
    simpa using (stable_zero (Y := Y) (a := (1 : Y.G)) (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,one_pow _⟩))
  intro x
  have co : Tendsto (fun i : ℕ => k*i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i (Nat.pos_of_ne_zero z)) tendsto_id
  have e := ((h x).comp co).const_mul (k:ℝ)
  apply e.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,← pow_mul,Nat.cast_mul]
  have hp : (k:ℝ) ≠ 0 := by exact_mod_cast z
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp

theorem Stable.inv (h : Y.Stable g t) : Y.Stable g⁻¹ t := by
  intro x
  simpa only [inv_pow,disp_inv] using h x

theorem Stable.zpow (h : Y.Stable g t) (k : ℤ) : Y.Stable (g^k) (|(k:ℝ)| * t) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    exact h.pow n
  | negSucc n =>
    rw [zpow_negSucc,Int.cast_negSucc,abs_neg,abs_of_nonneg (by positivity)]
    simpa using (h.pow (n+1)).inv

theorem positive_length [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (inf : ¬IsOfFinOrder g) : ∃ t, 0 < t ∧ Y.Stable g t := by
  obtain ⟨n,q,_,s⟩ := straight_power cover seg hyp hd inf Y.base
  obtain ⟨t,_,h⟩ := stable_exists g
  have a := orbit_bound hyp hd (h.pow n) Y.base s.bound s.turn s.long
  have pos : 0 < (n:ℝ)*t := by linarith [s.long]
  exact ⟨t,pos_of_mul_pos_right pos (Nat.cast_nonneg _),h⟩

end Engel.Stage
