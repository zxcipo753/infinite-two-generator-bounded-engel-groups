module

public import Engel.TrimmedOverlap

@[expose] public section

namespace Engel.Stage
open Subgroup Cone Metric Bounds
variable {Y : Stage} {u : ℕ} {E B : Subgroup Y.G}

/-- A short translator sends a point of the thickened pair hull
near the translated hull. Separation of maximal pairs controls the
length of a chord whose endpoints have this property. -/
theorem mixed_translate (geo : Geometry Y)
    (cnd : Y.Candidates (10^8) (L u) (Y.pairsAt u) (Y.orbitHull (10^8)))
    (he : E ∈ MaxPairs (Y.pairsAt u)) (test : Y.DirectedTest E)
    (hb : B ∈ Y.Axials (10^31)) {x y : Y.X}
    (hx : infDist x (Y.orbitHull (10^8) E) ≤ 5*10^8)
    (hy : infDist y (Y.orbitHull (10^8) E) ≤ 5*10^8)
    (ix : infDist x (Y.orbitHull (10^8) B) ≤ 20000*10^8)
    (iy : infDist y (Y.orbitHull (10^8) B) ≤ 20000*10^8) :
    dist x y ≤ 2001*(L u:ℝ) := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨g,t,pos,st,le,rfl⟩ := hb
  have inf := stable_infinite st pos
  obtain ⟨γ,ax⟩ := axis_exists geo.cover geo.segments geo.hyperbolic (by norm_num) inf
  have len : unitLength u ≤ L u := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  obtain ⟨a,b,_⟩ := pair_margins u
  have big : (10:ℝ)^50 < L u := by linarith
  let V := E.map (MulAut.conj g).toMonoidHom
  have hv : V ∈ MaxPairs (Y.pairsAt u) := cnd.maximal_invariant _ he g
  have ne : E ≠ V := by
    intro eq
    have m : g ∈ E := test.mem _ eq.symm
    have lower : BddBelow (Y.spectrum E) := ⟨0,fun _ h => h.1.le⟩
    have f : Y.systole E ≤ t := csInf_le lower ⟨pos,g,m,st⟩
    linarith [cnd.floor E he.1]
  have strong := retained_strong geo.cover geo.segments geo.hyperbolic (by norm_num)
    cnd (T := 10^31) (E := E) (Or.inl he)
  have target := retained_strong geo.cover geo.segments geo.hyperbolic (by norm_num)
    cnd (T := 10^31) (E := V) (Or.inl hv)
  have near {z : Y.X} (m : infDist z (Y.orbitHull (10^8) E) ≤ 5*10^8)
      (i : infDist z (Y.orbitHull (10^8) (powerGroup g)) ≤ 20000*10^8) :
      infDist z (Y.orbitHull (10^8) V) ≤ 4*((L u:ℝ)/16) := by
    have sm := axial_move geo.cover geo.segments geo.hyperbolic (by norm_num) inf ax st pos.le i
    obtain ⟨w,hw,d⟩ := (infDist_lt_iff strong.nonempty).mp
      (show infDist z (Y.orbitHull (10^8) E) < 6*10^8 by linarith)
    have mem : g • w ∈ Y.orbitHull (10^8) V := by
      unfold V
      rw [orbit_hull_image]
      exact Set.mem_image_of_mem _ hw
    apply (infDist_le_dist_of_mem mem).trans
    unfold disp at sm
    linarith [dist_triangle z (g • z) (g • w),Y.iso g z w]
  have diam (p q : Y.X) (i : infDist p (Y.orbitHull (10^8) E) ≤ 5*10^8)
      (j : infDist p (Y.orbitHull (10^8) V) ≤ 5*10^8)
      (k : infDist q (Y.orbitHull (10^8) E) ≤ 5*10^8)
      (l : infDist q (Y.orbitHull (10^8) V) ≤ 5*10^8) : dist p q ≤ 2000*(L u:ℝ) :=
    le_of_not_gt fun far => cnd.maximal_separated _ he _ hv ne ⟨p,q,far,i,j,k,l⟩
  have h := Tree.thick_bound (by positivity : 0 ≤ 2000*(L u:ℝ)) (by norm_num)
    (e := (L u:ℝ)/16) (by linarith) geo.hyperbolic
    (fun a b r lo hi => by
      obtain ⟨z,_,l,h⟩ := geo.segments a b r lo hi
      exact ⟨z,show dist a z + dist z b = dist a b by linarith,l,h⟩)
    strong target diam (hx.trans (by linarith only [big])) (hy.trans (by linarith only [big]))
    (near hx ix) (near hy iy)
  linarith

end Engel.Stage
