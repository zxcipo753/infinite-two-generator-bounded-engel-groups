module

public import Engel.AxialSelection

@[expose] public section

namespace Engel.Stage
open Cone Metric
variable {Y : Stage} {M D L q T : ℝ} {U V : Set Y.X}

theorem row_crossing {v : ℕ → Y.X} {n : ℕ} (hl : 0 < L)
    (len : ∀ i < n, dist (v i) (v (i+1)) ≤ 5*L)
    (far : 1900*L < dist (v 0) (v n)) :
    ∃ j < n, ∀ i ∈ ({j,j+1} : Set ℕ), 95*L ≤ dist (v 0) (v i) ∧ dist (v 0) (v i) ≤ 105*L := by
  classical
  have ex : ∃ j, 100*L ≤ dist (v 0) (v j) := ⟨n,by linarith⟩
  have lo := Nat.find_spec ex
  have hi := Nat.find_min' ex (m := n) (by linarith)
  have nz : Nat.find ex ≠ 0 := by
    intro e
    rw [e,dist_self] at lo
    linarith
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have prev := Nat.find_min ex (m := j) (by omega)
  rw [e] at lo
  have h : j < n := by omega
  have k := dist_triangle (v 0) (v j) (v (j+1))
  have step := len j h
  refine ⟨j,h,?_⟩
  rintro _ (rfl|rfl) <;> constructor <;> linarith

/-- Row data concern just the pair tree. No axis or mixed intersection
enters either the coarse density or the test on consecutive vertices. -/
structure EdgeRows (Y : Stage) (U V : Set Y.X) (D L q M : ℝ) : Prop where
  positive : 0 < L
  small : q+10*D ≤ L
  dense : ∀ x ∈ U, ∃ u ∈ V, dist u x ≤ 5*L
  paths : ∀ u ∈ V, ∀ w ∈ V, ∃ (n : ℕ) (v : ℕ → Y.X),
    v 0 = u ∧ v n = w ∧ Broken v n q D ∧
    (∀ i < n, dist (v i) (v (i+1)) ≤ 5*L) ∧
    ∀ i < n, ∀ g, Y.Moves (v i) (v (i+1)) M g → IsOfFinOrder g

theorem EdgeRows.near_vertex (r : Y.EdgeRows U V D L q M) (ne : U.Nonempty)
    (hd : 0 < D) {x : Y.X} (h : infDist x U ≤ 5*D) :
    ∃ u ∈ V, dist u x ≤ 6*L := by
  obtain ⟨a,ha,da⟩ := (infDist_lt_iff ne).mp (by linarith : infDist x U < 6*D)
  obtain ⟨u,hu,du⟩ := r.dense a ha
  obtain ⟨_,_,_,_,p,_,_⟩ := r.paths u hu u hu
  exact ⟨u,hu,by linarith [dist_triangle u a x,dist_comm a x,r.small,p.bound]⟩

/-- Extract a whole tested edge. A simultaneous small mover of
the two far points is torsion. This also handles points near a
thickened axis without choosing an orientation on the overlap. -/
theorem EdgeRows.torsion (r : Y.EdgeRows U V D L q M) (ne : U.Nonempty)
    (seg : Y.Segments) (hd : 0 < D) {x y : Y.X} (far : 2000*L < dist x y)
    (hx : infDist x U ≤ 5*D) (hy : infDist y U ≤ 5*D)
    {g : Y.G} {b : ℝ} (move : Y.Moves x y b g) (room : b+2*q+14*D ≤ M) :
    IsOfFinOrder g := by
  obtain ⟨a,ha,ax⟩ := r.near_vertex ne hd hx
  obtain ⟨c,hc,cy⟩ := r.near_vertex ne hd hy
  obtain ⟨n,v,rfl,rfl,p,len,test⟩ := r.paths a ha c hc
  have wide : 1900*L < dist (v 0) (v n) := by
    linarith [dist_triangle x (v 0) y,dist_triangle (v 0) (v n) y,dist_comm x (v 0),r.positive]
  obtain ⟨j,hj,e⟩ := row_crossing r.positive len wide
  have sm (i) (hi : i ∈ ({j,j+1} : Set ℕ)) : Y.disp g (v i) ≤ M := by
    have le : i ≤ n := by rcases hi with rfl|rfl <;> omega
    obtain ⟨lo,up⟩ := e i hi
    have ang := change_ends p.hyp hd (p.vertex (Nat.zero_le i) le le_rfl) ax cy
      (by linarith [dist_comm (v i) (v 0),p.bound,r.small])
      (by linarith [dist_triangle (v 0) (v i) (v n),p.bound,r.small])
    have ch : Chord x y {w | dist x w + dist w y = dist x y} := by
      intro s hs ht
      obtain ⟨w,_,l,k⟩ := seg x y s hs ht
      exact ⟨w,show dist x w + dist w y = dist x y by linarith,l,k⟩
    obtain ⟨w,hw,bound⟩ := chord_point p.hyp ch (v i)
    linarith [segment_disp p.hyp move.1 move.2 hw,disp_base_change g (v i) w]
  exact test j hj g ⟨sm j (Set.mem_insert _ _),sm _ (Set.mem_insert_of_mem _ rfl)⟩

theorem EdgeRows.mixed (r : Y.EdgeRows U V D L q M) (ne : U.Nonempty)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {g : Y.G} {γ : ℝ → Y.X} {t : ℝ} (axis : Y.AxisLine g γ)
    (st : Y.Stable g t) (pos : 0 < t) (short : t ≤ T) (room : T+2*q+41000*D ≤ M)
    {x y : Y.X} (hx : infDist x U ≤ 5*D) (hy : infDist y U ≤ 5*D)
    (ix : infDist x (Set.range γ) ≤ 20000*D) (iy : infDist y (Set.range γ) ≤ 20000*D) :
    dist x y ≤ 2000*L := by
  have sm (z : Y.X) (h : infDist z (Set.range γ) ≤ 20000*D) : Y.disp g z ≤ T+40048*D := by
    obtain ⟨s,hs⟩ := axis.1.nearest z
    linarith [axis_move hyp hd axis st pos.le s,disp_base_change g z (γ s)]
  exact le_of_not_gt (fun far => stable_infinite st pos (r.torsion ne seg hd far hx hy
    (g := g) (b := T+40048*D) ⟨sm x ix,sm y iy⟩ (by linarith)))

end Engel.Stage
