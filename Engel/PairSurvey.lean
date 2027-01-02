module

public import Engel.BridgeChart

@[expose] public section

namespace Engel.Stage
open Bounds Metric Subgroup
variable {Y : Stage} {γ : ℝ → Y.X} {u : ℕ} {σ : NC.Size} {E : Subgroup Y.G}
    {a b : Y.G} {x y l r p q : Y.X} {o t len : ℝ}

theorem pair_survey (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (S : Y.Scan γ (dist p q) (10^8) (pairError u) (10^35))
    (start : γ 0 = p) (stop : γ (dist p q) = q) (far : 2000*(L u:ℝ) < dist p q)
    (he : E ∈ Y.pairsAt u)
    (left : infDist p (Y.orbitHull (10^8) E) ≤ 5*10^8)
    (right : infDist q (Y.orbitHull (10^8) E) ≤ 5*10^8) :
    ∃ d, Y.Survey γ (dist p q) (pairError u) (L u) d E := by
  have ne := pair_core geo ret cls he
  have hn := pair_hull_nonempty geo ret cls he
  obtain ⟨a,b,x,y,l,r,h,hi,rfl⟩ := he
  let P := h.poles geo ret
  obtain ⟨e,ext,_⟩ := h.candidate geo ret cls
  rw [h.range_eq geo ret e,← h.pole_range geo ret] at ext
  have quiet := fun g (hg : g ∈ Y.edgeKernel u a b l r) =>
    ext.quiet geo.segments S (by norm_num) (h.kernel_finite geo ret)
      (h.normalizes geo ret cls) ne start stop left right hg
  have cap := h.row_cap hi
  have size := (scan_scale u).2
  have pos := S.pos
  have near (z : Y.X) (hz : infDist z (Y.orbitHull (10^8) (Y.pairGroup u a b l r)) ≤ 5*10^8) :
      ∃ t ∈ P.vertices, dist t z ≤ 6*(L u:ℝ) := by
    obtain ⟨k,hk,dk⟩ := (infDist_lt_iff hn).mp (hz.trans_lt (show (5:ℝ)*10^8 < 6*10^8 by norm_num))
    obtain ⟨t,ht,dt⟩ := P.dense ext ne cap (row_room u).1 k hk
    exact ⟨t,ht,by linarith [dist_triangle t k z,dist_comm k z,(scan_scale u).1]⟩
  obtain ⟨s,hs,ds⟩ := near p left
  obtain ⟨t,ht,dt⟩ := near q right
  refine ⟨_,h.scan_large geo,cap,fun v lo up => ?_⟩
  obtain ⟨o,i,j,window⟩ := P.window S.ruler start stop far lo up (by linarith) cap hs ht ds dt
  have ol : 0 ≤ o-nominal u x y := by linarith
  have oh : o+2*nominal u x y ≤ dist p q := by linarith
  refine ⟨o,i,j,P.window_turns S ol oh window ?_ quiet
    (fun _ w k edge => h.detects geo ret cls w k edge) (h.marks geo ret S.ruler ol oh window)⟩
  unfold P
  rw [h.pole_range geo ret]; rfl

theorem pair_inclusion (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*10^35) : Y.OverlapInclusion u := by
  have := geo.proper
  rintro E he B hb ⟨x,y,far,l,l',r,r'⟩
  obtain ⟨f,i,j,ruler⟩ := make_ruler geo.segments x y
  have pos := (scan_scale u).1
  have S : Y.Scan f (dist x y) (10^8) (pairError u) (10^35) :=
    ⟨ruler,geo.hyperbolic,by linarith,by linarith,pos,sq⟩
  obtain ⟨d,a⟩ := pair_survey geo ret cls S i j far he l r
  obtain ⟨h,b⟩ := pair_survey geo ret cls S i j far hb l' r'
  rcases le_total d h with le|le
  · exact Or.inr (a.containment b S le)
  exact Or.inl (b.containment a S le)

/-- Proposition 7.2, including both strict directions. -/
theorem overlap_and_containment (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*10^35)
    {B : Subgroup Y.G} (he : E ∈ Y.pairsAt u) (hb : B ∈ Y.pairsAt u)
    (overlap : Y.LargeOverlap (10^8) (L u) (Y.orbitHull (10^8) E) (Y.orbitHull (10^8) B)) :
    (E ≤ B ∨ B ≤ E) ∧ (E < B → 3/2*Y.systole B < Y.systole E) ∧
      (B < E → 3/2*Y.systole E < Y.systole B) :=
  ⟨pair_inclusion geo ret cls sq E he B hb overlap,strict_systole geo ret cls he hb,
    strict_systole geo ret cls hb he⟩

end Engel.Stage
