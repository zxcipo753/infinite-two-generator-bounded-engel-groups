module

public import Engel.PairScale
public import Engel.ReflectedMetric
public import Engel.ElementaryAxes

@[expose] public section

namespace Engel.Stage
open Subgroup Bounds
variable {Y : Stage} {u : ℕ} {a b : Y.G} {x y l r : Y.X} {σ : NC.Size}

/-- The local induction hypotheses used in the pair calculation. -/
structure PairData (Y : Stage) (u : ℕ) (σ : NC.Size) : Prop where
  history : History σ.c σ.p Y.G
  width : Y.AxisWidth
  finite : Y.FiniteControl
  displacement : Y.DisplacementBound (10^15) (A u)

theorem pair_data (ret : Retained Y u σ) : Y.PairData u σ :=
  ⟨ret.history,ret.width,ret.finite,ret.displacement⟩

structure Bridge (Y : Stage) (u : ℕ) (a b : Y.G) (x y l r : Y.X) : Prop where
  left : IsOfFinOrder a
  right : IsOfFinOrder b
  energy : unitLength u ≤ Y.energy a b
  near : dist x y ≤ Y.energy a b + 20000*10^8
  start : Y.disp a x ≤ 10000*10^8
  stop : Y.disp b y ≤ 10000*10^8
  xl : dist x l = dist x y/3
  ly : dist l y = dist x y - dist x y/3
  xr : dist x r = 2*dist x y/3
  ry : dist r y = dist x y - 2*dist x y/3

theorem choose_bridge (geo : Geometry Y) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (he : unitLength u ≤ Y.energy a b) :
    ∃ x y l r : Y.X, Y.Bridge u a b x y l r := by
  obtain ⟨m,n,_⟩ := pair_margins u
  obtain ⟨x,y,hx,hy,d⟩ := bridge_points (k := 10000*10^8) geo.segments geo.hyperbolic
    (by norm_num) (stable_zero ha) (stable_zero hb) le_rfl (by norm_num) (by linarith)
  have nn := dist_nonneg (x := x) (y := y)
  obtain ⟨l,_,xl,ly⟩ := geo.segments x y (dist x y/3) (by linarith) (by linarith)
  obtain ⟨r,_,xr,ry⟩ := geo.segments x y (2*dist x y/3) (by linarith) (by linarith)
  exact ⟨x,y,l,r,ha,hb,he,by linarith,hx,hy,xl,ly,xr,ry⟩

theorem swing_of_bridge (geo : Geometry Y) (ha : IsOfFinOrder a)
    (hy : Y.disp b y ≤ 10000*10^8) (hx : Y.disp a x ≤ 10000*10^8)
    (d : dist x y ≤ Y.energy a b + 20000*10^8)
    (big : 10^40 ≤ Y.energy a b) :
    Y.disp a x ≤ 10^35 ∧ 2*dist x y-10^35 ≤ Y.disp a y := by
  obtain ⟨w,hw,e⟩ := sublevel (k := 10000*10^8) geo.segments geo.hyperbolic
    (by norm_num) (stable_zero ha) le_rfl (by norm_num) y
  have h := two_points geo.segments hw hy
  rw [dist_comm w y] at h
  refine ⟨by linarith,?_⟩
  rcases le_total 0 ((Y.disp a y-10000*10^8)/2) with hd|hd
  · rw [max_eq_right hd] at e; linarith
  rw [max_eq_left hd] at e; linarith

theorem cyclic_moves (ctrl : Y.FiniteControl) (ha : IsOfFinOrder a)
    {g : Y.G} (h : g ∈ zpowers a) (z : Y.X) : Y.disp g z ≤ Y.disp a z + 3*10^35 := by
  have e := ctrl {a} (by rw [← zpowers_eq_closure]; exact ha.finite_zpowers)
    z (Y.disp a z) dist_nonneg (by rintro _ rfl; exact le_rfl)
  rw [← zpowers_eq_closure] at e
  exact e g h

theorem cyclic_swing (ctrl : Y.FiniteControl) (ha : IsOfFinOrder a)
    (pow : a^σ.p = 1) (near : Y.disp a x ≤ 10^35)
    (far : 2*dist x y-10^35 ≤ Y.disp a y)
    (g : Y.G) (hg : g ∈ zpowers a) (ne : g ≠ 1) : Y.Swing (10^35) (dist x y) x y g := by
  have back : a ∈ zpowers g := by
    obtain ⟨n,rfl⟩ := ha.mem_powers_iff_mem_zpowers.mpr hg
    change a^n ≠ 1 at ne
    have nz : a ≠ 1 := by intro e; rw [e,one_pow] at ne; contradiction
    rw [mem_zpowers_pow_iff,prime_order σ.prime pow nz]
    apply Nat.Coprime.gcd_eq_one
    apply Nat.Coprime.symm
    apply σ.prime.coprime_iff_not_dvd.mpr
    rintro ⟨k,rfl⟩
    exact ne (by rw [pow_mul,pow,one_pow])
  have fin := ha.finite_zpowers
  exact ⟨by linarith [cyclic_moves ctrl ha hg x],
    by linarith [cyclic_moves ctrl (NC.finite_order _ _ hg) back y]⟩

namespace Bridge
variable (h : Y.Bridge u a b x y l r)
include h

theorem margins (seg : Y.Segments) :
    100*pairTest u ≤ dist x y ∧
    (A u:ℝ)+100*((c u:ℝ)+12)*(3*pairTest u+10^15) < dist x y/5 := by
  obtain ⟨f,g,i⟩ := pair_margins u
  have e := h.energy
  have d := two_points seg h.start h.stop
  constructor <;> linarith

theorem unit (geo : Geometry Y) :
    Panel (10^8) (10^35) (dist x y) x y y x {l,r} :=
  Panel.unit geo.hyperbolic (by norm_num) (by norm_num)
    (by linarith [(h.margins geo.segments).1,(pair_margins u).1]) rfl h.xl h.ly h.xr h.ry

theorem turns (geo : Geometry Y) :
    Y.Swing (10^35) (dist x y) x y a ∧ Y.Swing (10^35) (dist x y) y x b := by
  have big : 10^40 ≤ Y.energy a b := by linarith [h.energy,(pair_margins u).1,(pair_margins u).2.1]
  have e : Y.energy b a = Y.energy a b := by simp only [Stage.energy,max_comm]
  have i := swing_of_bridge geo h.left h.stop h.start h.near big
  have j := swing_of_bridge geo h.right h.start h.stop
    (by rw [e,dist_comm]; exact h.near) (by rwa [e])
  rw [dist_comm y x] at j
  exact ⟨⟨by linarith [i.1],by linarith [i.2]⟩,⟨by linarith [j.1],by linarith [j.2]⟩⟩

theorem powers (geo : Geometry Y) (ret : Y.PairData u σ) (g : Y.G) (hg : g ∈ zpowers a)
    (ne : g ≠ 1) : Y.Swing (10^35) (dist x y) x y g := by
  have big : 10^40 ≤ Y.energy a b := by linarith [h.energy,(pair_margins u).1,(pair_margins u).2.1]
  obtain ⟨i,j⟩ := swing_of_bridge geo h.left h.stop h.start h.near big
  exact cyclic_swing (σ := σ) ret.finite h.left (torsion_power ret.history a h.left) i j g hg ne

theorem panel (geo : Geometry Y) (n : ℕ) :
    Panel (10^8) (10^35) (dist x y) x y (W a b n • x) (W a b n • y)
      (Y.marksOn a b l r n) :=
  (reflected_panel (h.unit geo) (h.turns geo).1 (h.turns geo).2 n).1

theorem finite (geo : Geometry Y) (ret : Y.PairData u σ) :
    Finite (Y.testGroup l r (10^15)) := by
  have := geo.proper
  have := geo.discrete
  apply test_finite ret.displacement
    (elementaryData geo.cover geo.segments geo.hyperbolic (by norm_num) ret.history (NC.odd σ))
  have non := mul_nonneg (show 0 ≤ (c u:ℝ)+12 by positivity)
    (show 0 ≤ 3*pairTest u+10^15 by linarith [(pair_margins u).1])
  linarith [(h.margins geo.segments).2,dist_triangle x l r,h.xl,h.xr]

end Bridge
end Engel.Stage
