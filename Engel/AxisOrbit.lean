module

public import Engel.BaseControl

@[expose] public section

namespace Engel.ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

theorem grid_interval {t : ℝ} (ht : 0 < t) (s r : ℝ) :
    ∃ i : ℤ, s+i*t ≤ r ∧ r ≤ s+((i+1:ℤ):ℝ)*t := by
  let i := ⌊(r-s)/t⌋
  have l := (le_div_iff₀ ht).mp (Int.floor_le ((r-s)/t))
  have h := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one ((r-s)/t))
  refine ⟨i,by unfold i; linarith,?_⟩
  rw [Int.cast_add,Int.cast_one]
  unfold i
  linarith

theorem near_orbit (hl : 10^20 ≤ L) (hyp : Hyperbolic Y.X (10^8))
    {g : Y.G} {γ : ℝ → Y.X} (a : Y.AxisLine g γ) {t : ℝ} (stable : Y.Stable g t)
    {z : Y.X} {s : ℝ} (near : dist (A.base z) (A.base (γ s)) ≤ 1300*10^15) (i : ℤ) :
    dist (A.base (g^i • z)) (A.base (γ (s+i*t))) ≤ 1400*10^15 := by
  have d := A.contract (x := g^i • γ s) (y := γ (s+i*t)) hl
    ((Stage.axis_translation hyp (by norm_num) a stable i s).trans (by norm_num))
  have e : dist (A.base (g^i • z)) (A.base (g^i • γ s)) ≤ 1300*10^15 := by
    rw [A.action,A.action,A.iso]; exact near
  linarith [dist_triangle (A.base (g^i • z)) (A.base (g^i • γ s)) (A.base (γ (s+i*t)))]

theorem orbit_grid (hl : 10^20 ≤ L) (ch : A.Chords) (hyp : Hyperbolic Y.X (10^8))
    {g : Y.G} {γ : ℝ → Y.X} (a : Y.AxisLine g γ) {t : ℝ} (stable : Y.Stable g t)
    (ht : 0 < t) {z : Y.X} {s : ℝ} (near : dist (A.base z) (A.base (γ s)) ≤ 1300*10^15)
    (move : dist (A.base z) (A.base (g • z)) ≤ 300*10^15) (r : ℝ) :
    ∃ i : ℤ, dist (A.base (γ r)) (A.base (g^i • z)) ≤ 15000*10^15 := by
  let p := fun j : ℤ => γ (s+j*t)
  let w := fun j : ℤ => A.base (g^j • z)
  have d (j : ℤ) : dist (w j) (A.base (p j)) ≤ 1400*10^15 := A.near_orbit hl hyp a stable near j
  obtain ⟨i,l,h⟩ := grid_interval ht s r
  have step : dist (w i) (w (i+1)) ≤ 300*10^15 := by
    unfold w
    rw [zpow_add,zpow_one,mul_smul,A.action,A.action,A.iso]
    exact move
  have close : dist (A.base (p i)) (A.base (p (i+1))) ≤ 3200*10^15 := by
    linarith [d i,d (i+1),dist_triangle (A.base (p i)) (w i) (A.base (p (i+1))),
      dist_triangle (w i) (w (i+1)) (A.base (p (i+1))),dist_comm (A.base (p i)) (w i)]
  have on : dist (p i) (γ r) + dist (γ r) (p (i+1)) = dist (p i) (p (i+1)) := by
    unfold p
    rw [a.1,a.1,a.1,abs_of_nonpos (sub_nonpos.mpr l),abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (l.trans h))]
    ring
  have b := ch _ _ _ _ (by norm_num) close on
  refine ⟨i,?_⟩
  change dist (A.base (γ r)) (w i) ≤ _
  linarith [d i,dist_triangle_left (A.base (γ r)) (w i) (A.base (p i)),
    dist_comm (w i) (A.base (p i))]

theorem joint_base [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (hl : 10^20 ≤ L) (ch : A.Chords) (cover : Y.CompactCover)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    {g : Y.G} (inf : ¬ IsOfFinOrder g) {x z : Y.X}
    (hx : dist (A.base x) (A.base (g • x)) ≤ 300*10^15)
    (hz : dist (A.base z) (A.base (g • z)) ≤ 300*10^15) :
    ∃ i : ℤ, dist (A.base x) (A.base (g^i • z)) ≤ 17000*10^15 := by
  obtain ⟨γ,a⟩ := Stage.axis_exists cover seg hyp (by norm_num) inf
  obtain ⟨t,ht,h⟩ := Stage.positive_length cover seg hyp (by norm_num) inf
  obtain ⟨r,hr⟩ := A.near_axis hl ch seg hyp width inf a hx
  obtain ⟨s,hs⟩ := A.near_axis hl ch seg hyp width inf a hz
  obtain ⟨i,hi⟩ := A.orbit_grid hl ch hyp a h ht hs hz r
  exact ⟨i,(dist_triangle _ (A.base (γ r)) _).trans (by linarith)⟩

end Engel.ConeAction
