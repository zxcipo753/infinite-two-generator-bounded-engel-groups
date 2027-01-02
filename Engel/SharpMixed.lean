module

public import Engel.RowDensity
public import Engel.SelectedGroups
public import Engel.EndpointTheorem

@[expose] public section

namespace Engel.Stage
open Bounds Metric Subgroup
variable {Y : Stage} {u : ℕ} {σ : NC.Size} {E F : Subgroup Y.G}
    {a b : Y.G} {x y l r : Y.X}

theorem row_room (u : ℕ) :
    10^5*(10:ℝ)^35 ≤ L u ∧ 10^31 + 2*(15*(10:ℝ)^35) + 41000*10^8 ≤ pairTest u/2 := by
  obtain ⟨h,k,_⟩ := pair_margins u
  have le : unitLength u ≤ L u := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  constructor <;> linarith

theorem Bridge.row_cap (h : Y.Bridge u a b x y l r) (hi : Y.energy a b ≤ 3*unitLength u) :
    nominal u x y + pairError u ≤ 4*(L u:ℝ) := by
  obtain ⟨h₁,h₂,_⟩ := pair_margins u
  have one : 1 ≤ (2:ℝ)^m u := one_le_pow₀ (by norm_num)
  have le : unitLength u ≤ L u := div_le_self (by positivity) one
  have size := mul_le_mul_of_nonneg_left (h.near.trans
    (add_le_add_left hi (20000*10^8))) (by positivity : 0 ≤ (2:ℝ)^m u)
  have cancel : (2:ℝ)^m u * unitLength u = L u := mul_div_cancel₀ _ (by positivity)
  unfold nominal pairError
  rw [pairTest_eq] at h₂
  linarith

theorem Bridge.step_test (h : Y.Bridge u a b x y l r) (geo : Geometry Y)
    (ret : Y.PairData u σ) (cls : σ.c = c u)
    (w : Factors.Star (NC.Cp σ)) (j : Bool) {s t : Y.X}
    (hs : dist s ((h.poles geo ret).f w • (h.poles geo ret).p j) ≤ 4*10^35)
    (ht : dist t ((h.poles geo ret).f w • (h.poles geo ret).p (!j)) ≤ 4*10^35)
    (g : Y.G) (mv : Y.Moves s t (pairTest u/2) g) : g ∈ Y.edgeKernel u a b l r := by
  let P := h.poles geo ret
  have mem : P.f w ∈ Y.pairSpan (m u) a b := by
    rw [← h.pole_range geo ret]; exact ⟨w,rfl⟩
  have bd := (pair_margins u).1
  have move {p z : Y.X} (hp : dist p z ≤ 4*10^35) (sm : Y.disp g p ≤ pairTest u/2) :
      Y.disp g z ≤ pairTest u := by
    linarith [disp_base_change g z p,dist_comm z p]
  have h₁ := move hs mv.1
  have h₂ := move ht mv.2
  have small : Y.Moves (P.f w • x) (P.f w • W a b (m u-1) • x) (pairTest u) g := by
    cases j
    · simpa only [P,Moves,poles,pole,Bool.not_false,ite_false,ite_true,
        Bool.false_eq_true,one_smul] using And.intro h₁ h₂
    simpa only [P,Moves,poles,pole,Bool.not_true,ite_false,ite_true,
      Bool.false_eq_true,one_smul] using And.intro h₂ h₁
  have result := h.endpoint_test geo ret cls (P.f w) mem g small
  unfold edgeKernel
  generalize m u - 1 = n at result ⊢
  exact @result

variable (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
include geo ret cls

theorem pair_core (he : E ∈ Y.pairsAt u) :
    (Y.LineCore (Y.orbitSet E Y.base)).Nonempty := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨t,pos,g,mem,st⟩ := (pair_source geo ret cls he).2.1
  obtain ⟨γ,ax⟩ := axis_exists geo.cover geo.segments geo.hyperbolic
    (by norm_num) (stable_infinite st pos)
  exact ⟨_,ax.in_core mem 0⟩

theorem pair_hull_nonempty (he : E ∈ Y.pairsAt u) : (Y.orbitHull (10^8) E).Nonempty := by
  obtain ⟨z,hz⟩ := pair_core geo ret cls he
  exact ⟨z,show infDist z (Y.LineCore (Y.orbitSet E Y.base)) ≤ 10000*10^8 by
    rw [infDist_zero_of_mem hz]; norm_num⟩

/-- No comparison or maximality hypothesis is needed for the rows. -/
theorem pair_rows (he : E ∈ Y.pairsAt u) :
    ∃ V, Y.EdgeRows (Y.orbitHull (10^8) E) V (10^8) (L u) (15*10^35) (pairTest u/2) := by
  have ne := pair_core geo ret cls he
  obtain ⟨a,b,x,y,l,r,h,hi,rfl⟩ := he
  let P := h.poles geo ret
  obtain ⟨e,ext,_⟩ := h.candidate geo ret cls
  rw [h.range_eq geo ret e,← h.pole_range geo ret] at ext
  have room := (row_room u).1
  have cap := h.row_cap hi
  refine ⟨P.vertices,by linarith,by linarith,P.dense ext ne cap room,?_⟩
  intro p hp q hq
  obtain ⟨n,v,s,t,br,_,edge⟩ := P.path hp hq
  refine ⟨n,v,s,t,br,?_,?_⟩
  · intro i hi
    obtain ⟨w,j,h₁,h₂⟩ := edge i hi
    linarith [P.mesh h₁ h₂ cap]
  intro i hi g mv
  obtain ⟨w,j,h₁,h₂⟩ := edge i hi
  have := h.kernel_finite geo ret
  exact NC.finite_order _ _ (h.step_test geo ret cls w j h₁ h₂ g mv)

theorem mixed_axis_sharp (he : E ∈ Y.pairsAt u)
    {g : Y.G} {γ : ℝ → Y.X} {t : ℝ} (ax : Y.AxisLine g γ)
    (st : Y.Stable g t) (pos : 0 < t) (short : t ≤ 10^31)
    (hx : infDist x (Y.orbitHull (10^8) E) ≤ 5*10^8)
    (hy : infDist y (Y.orbitHull (10^8) E) ≤ 5*10^8)
    (ix : infDist x (Set.range γ) ≤ 20000*10^8) (iy : infDist y (Set.range γ) ≤ 20000*10^8) :
    dist x y ≤ 2000*(L u:ℝ) := by
  obtain ⟨_,rows⟩ := pair_rows geo ret cls he
  exact rows.mixed (pair_hull_nonempty geo ret cls he) geo.segments geo.hyperbolic
    (by norm_num) ax st pos short (row_room u).2 hx hy ix iy

theorem mixed_hulls_sharp (he : E ∈ Y.pairsAt u) (hf : F ∈ Y.Axials (10^31)) :
    ¬ Y.LargeOverlap (10^8) (L u) (Y.orbitHull (10^8) E) (Y.orbitHull (10^8) F) := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨_,rows⟩ := pair_rows geo ret cls he
  rintro ⟨x,y,far,hx,ix,hy,iy⟩
  exact far.not_ge (rows.mixed_hulls geo.cover geo.segments geo.hyperbolic (by norm_num)
    (pair_hull_nonempty geo ret cls he) hf (by linarith [(row_room u).2]) hx hy ix iy)

end Engel.Stage
