module

public import Engel.AxisOrbit

@[expose] public section

namespace Engel.ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

include A in
theorem joint_quotient (hl : 10^20 ≤ L) (ch : A.Chords) (cover : Y.CompactCover)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8)) {g : Z.G} (inf : ¬ IsOfFinOrder g)
    {x z : Z.X} (hx : Z.disp g x ≤ 10^15) (hz : Z.disp g z ≤ 10^15) :
    ∃ i : ℤ, dist x (g^i • z) ≤ 18000*10^15 := by
  have hb : (0:ℝ) < 10^15 := by norm_num
  have big : 1000*(10:ℝ)^15 ≤ 10^35 := by norm_num
  have ext (y : Z.X) (on : dist x y + dist y z = dist x z) :
      A.outside (10^15) y ∧ Z.disp g y ≤ 10*10^15 := by
    have e := (Stage.segment_disp hyp' hx hz on).trans
      (by norm_num : (10:ℝ)^15+2*10^8 ≤ 10*10^15)
    refine ⟨?_,e⟩
    by_contra bad
    obtain ⟨F,fin,sub⟩ := A.inside hb bad
    exact inf (NC.finite_order F g (sub _ e))
  obtain ⟨v,rfl⟩ := A.quotient.onto x
  obtain ⟨ev,sv⟩ := ext _ (by simp : dist (A.project v) (A.project v) + _ = _)
  obtain ⟨u,hu,d,_⟩ := A.preferred hb big ev g sv
  have mu := d.trans_le sv
  obtain ⟨w,hw,mw⟩ := A.along_set hb big seg' {u} v z (by rintro _ rfl; exact mu)
    (fun y on => ⟨(ext y on).1,by rintro _ rfl; rw [hu]; exact (ext y on).2⟩)
  obtain ⟨a,ha⟩ := A.radial_near hb.le v ev
  obtain ⟨b,hb'⟩ := A.radial_near hb.le w (by rw [hw]; exact (ext z (by simp)).1)
  have iu : ¬ IsOfFinOrder u := by
    intro fin
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    exact inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← hu,← map_pow,e,map_one]⟩)
  obtain ⟨i,hi⟩ := A.joint_base hl ch cover seg hyp width iu (A.radial_move ha mu hb.le)
    (A.radial_move hb' (mw u rfl) hb.le)
  have short := Cone.quotient_short A.quotient v (u^i • w)
  rw [A.equiv,map_zpow,hu,hw] at short
  refine ⟨i,short.trans ?_⟩
  rw [A.action] at hi
  linarith [dist_triangle v (A.base a) (u^i • w),
    dist_triangle (A.base a) (u^i • A.base b) (u^i • w),
    A.iso (u^i) (A.base b) w,dist_comm w (A.base b)]

include A in
/-- Equation (11) on the new action. For short translations compare
two radial lifts on a single orbit upstairs. -/
theorem restore_width (hl : 10^20 ≤ L) (ch : A.Chords) (cover : Y.CompactCover)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8)) : Z.AxisWidth := by
  intro g inf γ a x
  obtain ⟨t,ht,h⟩ := Stage.stable_exists g
  by_cases large : 1000*10^8 ≤ t
  · linarith [Stage.long_axis hyp' (by norm_num) a h large x]
  have z : Z.disp g (γ 0) ≤ 10^15 := by
    linarith [Stage.axis_move hyp' (by norm_num) a h ht 0]
  obtain ⟨y,my,d⟩ := Stage.sublevel seg' hyp' (by norm_num) h ht
    (by linarith : t + 10000*10^8 ≤ 10^15) x
  obtain ⟨i,hi⟩ := A.joint_quotient hl ch cover seg hyp width seg' hyp' inf my z
  have tr := Stage.axis_translation hyp' (by norm_num) a h i 0
  have u := max_le (show (0:ℝ) ≤ Z.disp g x / 2 from div_nonneg dist_nonneg (by norm_num))
    (by linarith : (Z.disp g x - 10^15)/2 ≤ Z.disp g x/2)
  apply (Metric.infDist_le_dist_of_mem (show γ (0+i*t) ∈ Set.range γ from ⟨_,rfl⟩)).trans
  linarith [dist_triangle x y (γ (0+i*t)),dist_triangle y (g^i • γ 0) (γ (0+i*t))]

end Engel.ConeAction

namespace Engel.Stage
variable {Y : Stage} {g : Y.G}

/-- Equation (13) for all loxodromics. The same line works for the square. -/
theorem infinite_square [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (width : Y.AxisWidth) (inf : ¬ IsOfFinOrder g) (x : Y.X) :
    Y.disp g x ≤ Y.disp (g^2) x + 10*10^20 := by
  obtain ⟨γ,a⟩ := axis_exists cover seg hyp (by norm_num) inf
  obtain ⟨s,hs⟩ := a.1.nearest x
  obtain ⟨t,ht,h⟩ := stable_exists g
  have u := disp_base_change g x (γ s)
  have m := axis_move hyp (by norm_num) a h ht s
  have a' := a.pow (by decide : 0 < 2)
  have sq := h.pow 2
  rw [Nat.cast_ofNat] at sq
  by_cases big : 1000*10^8 ≤ 2*t
  · linarith [long_axis hyp (by norm_num) a' sq big x]
  have inf' : ¬ IsOfFinOrder (g^2) := by
    intro fin
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    exact inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨2*n,by omega,by rw [pow_mul,e]⟩)
  linarith [width _ inf' γ a' x]

end Engel.Stage
