module

public import Engel.PolarBounds

@[expose] public section

namespace Engel.ConeAction
open Subgroup Real
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))

theorem deep_lift (v : A.nodes) {x : Z.X}
    (far : 10*10^15 < dist x v.val) (near : dist x v.val < 10^35-100*10^15)
    {g : Z.G} (move : Z.disp g x ≤ 10^15) :
    ∃ (w : A.V) (t : Y.G), A.project w = x ∧ f t = g ∧ t ∈ A.groupAt v ∧
      10*10^15 < dist (A.vertex v) w ∧ dist (A.vertex v) w < 10^35-90*10^15 ∧
      dist w (t • w) ≤ 10^15 := by
  obtain ⟨w,rfl,e⟩ := A.approx v x (by norm_num : (0:ℝ) < 10^15)
  have close : dist (A.vertex v) w < 10^35-90*10^15 := by linarith [dist_comm w (A.vertex v)]
  have lower : 10*10^15 < dist (A.vertex v) w := by
    have q := Cone.quotient_short A.quotient w (A.vertex v)
    rw [(A.vertex_spec v).2,dist_comm w _] at q
    exact far.trans_le q
  have away (u) (hu : u ∈ A.apex) : 10*10^15 ≤ dist w u := by
    by_cases eq : u = A.vertex v
    · rw [eq,dist_comm]; exact lower.le
    linarith [A.apart _ (A.vertex_spec v).1 u hu (Ne.symm eq),dist_triangle (A.vertex v) w u]
  have gap (k : f.ker) (ne : k ≠ 1) : 4*10^15 ≤ dist w (k • w) :=
    le_trans (le_min (by norm_num) (by norm_num))
      (A.kernel w _ (by norm_num) away k.val k.property (fun a => ne (Subtype.ext a)))
  obtain ⟨y,hy,dy⟩ := Cone.local_onto A.quotient gap (u := g • A.project w)
    ((dist_comm _ _).trans_le move)
  obtain ⟨u,rfl⟩ := A.epi g
  obtain ⟨k,hk,t⟩ := A.fibers (u • w) y ((A.equiv u w).trans hy.symm)
  have small : dist w ((k*u) • w) ≤ 10^15 := by
    rw [mul_smul,t,dist_comm,dy,dist_comm]; exact move
  refine ⟨w,k*u,rfl,by rw [map_mul,hk,one_mul],?_,lower,close,small⟩
  by_contra out
  linarith [A.separated_up v (k*u) out,dist_triangle (A.vertex v) w ((k*u) • A.vertex v),
    dist_triangle w ((k*u) • w) ((k*u) • A.vertex v),A.iso (k*u) w (A.vertex v),
    dist_comm w (A.vertex v)]

theorem inner_speed {ρ r b a : ℝ} (hr : 0 < ρ) (hb : b/2 < r) (hp : 0 < r)
    (h : sinh r * a ≤ π*sinh ρ*sinh (b/2)) :
    a < 10*π*sinh ρ := by
  have pos := mul_pos pi_pos (sinh_pos_iff.mpr hr)
  have p := mul_lt_mul_of_pos_left (sinh_lt_sinh.mpr hb) pos
  apply lt_of_mul_lt_mul_left _ (sinh_pos_iff.mpr hp).le
  linarith [mul_pos pos (sinh_pos_iff.mpr hp)]

theorem inner_double {ρ r b a c d : ℝ} (hr : 0 < ρ) (ht : r ≤ ρ) (hp : 0 < r) (hb : 10 ≤ b)
    (small : sinh r * a ≤ π*sinh ρ*sinh (b/2)) (bound : c ≤ a+1)
    (large : 2*sinh ρ*sinh (d/2) ≤ sinh r * (c+1)) :
    d ≤ 2*b := by
  have hs := sinh_pos_iff.mpr hr
  have pos := sinh_pos_iff.mpr hp
  have h : 5 ≤ sinh (b/2) := by
    linarith [self_le_sinh_iff.mpr (by linarith : 0 ≤ b/2)]
  have j : π*sinh (b/2) + 2 ≤ 2*sinh b := by
    have lo : 5 ≤ cosh (b/2) := h.trans (sinh_lt_cosh _).le
    have e := sinh_two_mul (b/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
    nlinarith [pi_lt_four]
  have u : sinh (d/2) ≤ sinh b := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*sinh ρ by positivity)
    linarith [mul_le_mul_of_nonneg_left bound pos.le,sinh_le_sinh.mpr ht,
      mul_le_mul_of_nonneg_left j hs.le]
  linarith [sinh_le_sinh.mp u]

theorem finite_interior (hl : 10^36 ≤ L) (radii : A.Radii) (ctrl : Y.FiniteControl)
    (floor : A.LengthFloor) (v : A.nodes) {w : A.V} {t : Y.G} (mem : t ∈ A.groupAt v)
    (old : LocalOld f (A.groupAt v) {f t})
    (far : 10*10^15 < dist (A.vertex v) w)
    (near : dist (A.vertex v) w < 10^35-90*10^15) (move : dist w (t • w) ≤ 10^15) :
    ∀ u ∈ zpowers t, dist w (u • w) ≤ 2*10^15 := by
  let r := dist (A.vertex v) w
  have hp : 0 < r := by unfold r; linarith
  have ht : r < 10^35 := by unfold r; linarith
  have pos : 0 < L := by linarith
  obtain ⟨x,hx⟩ := radii v w r rfl hp ht
  have a := (hx t mem).1 _ (by unfold r; linarith) (by unfold r; linarith) move
  have fin : IsOfFinOrder t := by
    by_contra inf
    obtain ⟨d,h,lo⟩ := floor v t mem old inf
    have k := inner_speed (by norm_num : (0:ℝ) < 10^35) (by unfold r; linarith : 10^15/2 < r) hp a
    linarith [(div_lt_iff₀ pos).mp k,Stage.stable_le h x]
  intro u hu
  have all : zpowers t ≤ A.groupAt v := zpowers_le.mpr mem
  apply inner_double (by norm_num) ht.le hp (by norm_num) a _ (hx u (all hu)).2
  have h : Y.disp u x ≤ Y.disp t x + 3*10^35 := by
    have h := ctrl {t} (by rw [← zpowers_eq_closure]; exact fin.finite_zpowers)
      x (Y.disp t x) dist_nonneg (by rintro _ rfl; exact le_rfl)
    rw [← zpowers_eq_closure] at h
    exact h u hu
  rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ pos]
  linarith

end Engel.ConeAction
