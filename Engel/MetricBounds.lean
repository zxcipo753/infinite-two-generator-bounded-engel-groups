module

public import Engel.TranslationLength
public import Engel.Axis

@[expose] public section

namespace Engel
variable {X : Type} [MetricSpace X] {D α : ℝ}

/-- Equation (3), allowing an error in both projections. -/
theorem projections (hyp : Hyperbolic X D) {C : Set X}
    (qc : ∀ u ∈ C, ∀ v ∈ C, ∀ z, Metric.infDist z C ≤ gp u v z + α)
    {x y p q : X} (hp : p ∈ C) (hq : q ∈ C) {e : ℝ}
    (px : dist x p ≤ Metric.infDist x C + e)
    (qy : dist y q ≤ Metric.infDist y C + e)
    (far : 2*(α+e)+2*D < dist p q) (hd : 0 ≤ D) :
    dist x p + dist p q + dist q y - 4*(α+e)-2*D ≤ dist x y := by
  have a : gp q x p ≤ α+e := by
    have k := qc p hp q hq x
    unfold gp at k ⊢
    linarith [dist_comm p x,dist_comm x q]
  have b : α+e+D < gp q y p := by
    have k := qc p hp q hq y
    unfold gp at k ⊢
    linarith [dist_comm y p,dist_comm y q]
  have u := gp_turn hyp a b
  have t := qc p hp q hq y
  unfold gp at u t
  linarith [dist_comm p x,dist_comm y p,dist_comm y q]

theorem chord_set {x y : X} {C : Set X} (hyp : Hyperbolic X D)
    (h : Chord x y C) (z : X) : Metric.infDist z C ≤ gp x y z + 2*D := by
  obtain ⟨w,hw,e⟩ := chord_point hyp h z
  exact (Metric.infDist_le_dist_of_mem hw).trans e

namespace Stage
variable {Y : Stage} {x y z : Y.X} {d e k t : ℝ}

/-- Equation (6) at the chosen point, with the short chord case included. -/
theorem toward_center (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (he : 0 ≤ e) (S : Set Y.G) (hx : ∀ a ∈ S, Y.disp a x ≤ d)
    (hy : ∀ a ∈ S, Y.disp a y ≤ e)
    (on : dist x z + dist z y = dist x y)
    (level : dist x z = min (d/2+e+10*D) (dist x y)) :
    ∀ a ∈ S, Y.disp a z ≤ 3*e + 4*D := by
  intro a ha
  have mx := hx a ha
  have my := hy a ha
  rcases le_total (dist x y) (d/2+e+10*D) with near|far
  · rw [min_eq_right near] at level
    have eq := dist_eq_zero.mp (show dist z y = 0 by linarith)
    rw [eq]
    linarith
  rw [min_eq_left far] at level
  unfold disp at mx my ⊢
  have p : dist y z - e ≤ gp z x y := by
    unfold gp
    linarith [dist_comm z y,dist_comm x y,dist_comm x z]
  have q : dist y z - e ≤ gp (a • x) x y := by
    unfold gp
    linarith [dist_triangle (a • y) y (a • x),dist_comm y (a • y),
      dist_comm (a • x) x,dist_comm y x,dist_comm y z,Y.iso a y x]
  have u : dist y z - e - D ≤ gp (a • z) (a • x) y := by
    unfold gp
    rw [Y.iso]
    linarith [dist_triangle (a • y) y (a • z),dist_triangle (a • y) y (a • x),
      dist_comm y (a • y),dist_comm x y,dist_comm x z,dist_comm y z,Y.iso a y z,Y.iso a y x]
  have h := gp_link hyp (gp_link hyp p q) u
  unfold gp at h
  linarith [dist_triangle y (a • y) (a • z),Y.iso a y z]

theorem sublevel_open (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {g : Y.G} (h : Y.Stable g t) (ht : 0 ≤ t) (hk : t+10000*D ≤ k) :
    ∃ x : Y.X, Y.disp g x < k := by
  by_contra! bad
  let r := sInf (Set.range (Y.disp g))
  have hr : k ≤ r := le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨Y.base⟩)
    (by rintro _ ⟨x,rfl⟩; exact bad x)
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty_iff_nonempty.mpr ⟨Y.base⟩) (by linarith : r < r+D)
  have turn : gp (g⁻¹ • x) (g • x) x ≤ 4*D := by
    by_contra! big
    obtain ⟨w,_,hw,hw'⟩ := seg x (g • x) (4*D) (by linarith)
      (by change _ ≤ Y.disp g x; linarith [bad x])
    have uw : dist x (g⁻¹ • w) = dist x (g • x)-4*D := by
      rw [← Y.iso g x (g⁻¹ • w),smul_inv_smul,dist_comm,hw']
    have a : 4*D ≤ gp (g⁻¹ • w) (g⁻¹ • x) x := by
      unfold gp
      rw [uw,Y.iso,dist_comm w x,hw]
      have e := Y.disp_inv g x
      have l := bad x
      unfold disp at e l
      linarith
    have b : 4*D-D ≤ gp w (g • x) x := by unfold gp; linarith
    have z := gp_link hyp (gp_link hyp a (by rw [gp_comm]; exact big.le :
      4*D ≤ gp (g • x) (g⁻¹ • x) x)) b
    have l : r ≤ Y.disp g w := csInf_le
      ⟨k,by rintro _ ⟨v,rfl⟩; exact bad v⟩ ⟨w,rfl⟩
    rw [← Y.disp_inv g w] at l
    unfold gp at z
    unfold disp at l hx
    linarith [dist_comm w (g⁻¹ • w)]
  linarith [orbit_bound hyp hd h x (by positivity) turn (by linarith [bad x]),bad x]

theorem sublevel_quasiconvex (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {g : Y.G} (h : Y.Stable g t) (ht : 0 ≤ t) (hk : t+10000*D ≤ k)
    (hx : Y.disp g x ≤ k) (hy : Y.disp g y ≤ k) (o : Y.X) :
    Metric.infDist o {w | Y.disp g w ≤ k} ≤ gp x y o + 50*D := by
  have ch : Chord x y {w | dist x w + dist w y = dist x y} := by
    intro r hr he
    obtain ⟨w,_,a,b⟩ := seg x y r hr he
    exact ⟨w,show dist x w + dist w y = dist x y by linarith,a,b⟩
  obtain ⟨v,hv,dv⟩ := chord_point hyp ch o
  have a := segment_disp hyp hx hy hv
  obtain ⟨w,hw,dw⟩ := sublevel seg hyp hd h ht hk v
  have m : max 0 ((Y.disp g v-k)/2) ≤ D := max_le hd.le (by linarith)
  exact (Metric.infDist_le_dist_of_mem (show w ∈ {w | Y.disp g w ≤ k} from hw)).trans
    (by linarith [dist_triangle o v w])

end Stage
end Engel
