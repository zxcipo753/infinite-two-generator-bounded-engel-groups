module

public import Engel.TrackLabels

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {g h : Words} {a c k : ℤ} {x y z p q : Point}

open Metric

theorem near_vertex (p : Point) : ∃ a : Words, dist (vertex a) p ≤ unit := by
  obtain ⟨x,h⟩ := base_ray p
  obtain ⟨a,b,l,r⟩ := edge_cover 1 x p h
  have t : dist (vertex a) (vertex b) ≤ unit := by
    rw [vertex_dist,span]
    exact mul_le_of_le_one_left unit_pos.le (by exact_mod_cast l)
  change dist (vertex a) p + dist p (vertex b) = _ at r
  exact ⟨a,by linarith [dist_nonneg (x := p) (y := vertex b)]⟩

theorem interior_vertex (a c : Words) (far : 10*unit < dist (vertex a) (vertex c)) :
    ∃ u, vertex u ∈ arc (vertex a) (vertex c) ∧ dist (vertex a) (vertex u) = 3*unit := by
  have n : 3 ≤ steps a c := by
    rw [vertex_dist,span] at far
    have := lt_of_mul_lt_mul_right far unit_pos.le
    exact_mod_cast (show (3:ℝ) ≤ steps a c by linarith)
  obtain ⟨u,h,k⟩ := word_point _ _ _ n
  refine ⟨u,?_,by rw [vertex_dist,span,h]; norm_num⟩
  change dist _ _ + dist _ _ = _
  rw [vertex_dist,vertex_dist,vertex_dist,span,span,span,h,k,Nat.cast_sub n]; ring

theorem track_mid {a c : Words} (l : infDist x (track i b g) ≤ unit/2)
    (r : infDist y (track i b g) ≤ unit/2)
    (x' : dist (vertex a) x ≤ unit) (y' : dist (vertex c) y ≤ unit)
    (far : 10*unit < dist (vertex a) (vertex c))
    (e : z ∈ arc (vertex a) (vertex c)) (d : dist (vertex a) z = 3*unit) :
    z ∈ track i b g := by
  have ne : (track i b g).Nonempty := ⟨_,site_mem i b g 0⟩
  have pos := unit_pos
  obtain ⟨p,hp,t⟩ := (infDist_lt_iff ne).mp (l.trans_lt (by linarith : unit/2 < unit))
  obtain ⟨q,hq,u⟩ := (infDist_lt_iff ne).mp (r.trans_lt (by linarith : unit/2 < unit))
  apply track_arc hp hq
  apply arc_trim e
  · linarith [dist_triangle (vertex a) x p]
  change dist _ _ + dist _ _ = _ at e
  linarith [dist_comm z (vertex c),dist_triangle (vertex c) y q]

theorem track_overlap (pos : 0 < b)
    (l : infDist x (track i b g) ≤ unit/2) (r : infDist y (track i b g) ≤ unit/2)
    (l' : infDist x (track j b h) ≤ unit/2) (r' : infDist y (track j b h) ≤ unit/2)
    (far : (100*b:ℝ)*unit < dist x y) :
    i = j ∧ ∃ z : ℤ, h = g * initial i b ^ z := by
  obtain ⟨a,x'⟩ := near_vertex x
  obtain ⟨c,y'⟩ := near_vertex y
  have b1 : unit ≤ b*unit := le_mul_of_one_le_left unit_pos.le (by exact_mod_cast pos)
  have e := dist_triangle x (vertex a) y
  rw [dist_comm x (vertex a)] at e
  have f := dist_triangle (vertex a) (vertex c) y
  have z : 10*unit < dist (vertex a) (vertex c) := by linarith [unit_pos]
  have z' := z
  rw [dist_comm] at z'
  obtain ⟨u,m,d⟩ := interior_vertex a c z
  obtain ⟨v,n,k⟩ := interior_vertex c a z'
  refine track_recognition pos (track_mid l r x' y' z m d) (track_mid r l y' x' z' n k)
    (track_mid l' r' x' y' z m d) (track_mid r' l' y' x' z' n k) ?_
  have h₁ := dist_triangle (vertex a) (vertex u) (vertex c)
  have h₂ := dist_triangle (vertex u) (vertex v) (vertex c)
  rw [dist_comm (vertex v) (vertex c),vertex_dist u v,span] at h₂
  have t : (2*(16*b+1):ℝ)*unit < steps u v * unit := by linarith [unit_pos]
  exact_mod_cast lt_of_mul_lt_mul_right t unit_pos.le

theorem track_stabilizer (pos : 0 < b) (eq : track i b h = track i b g) :
    ∃ z : ℤ, h = g * initial i b ^ z := by
  obtain ⟨n,lt⟩ := exists_nat_gt (((100*b:ℝ)*unit)/period i b)
  have far : (100*b:ℝ)*unit < dist (site i b g 0) (site i b g n) := by
    rw [site_dist _ _ _ (by omega)]
    simpa using (div_lt_iff₀ (period_pos i b)).mp lt
  have a (u : ℤ) : infDist (site i b g u) (track i b g) ≤ unit/2 := by
    rw [infDist_zero_of_mem (site_mem i b g u)]; linarith [unit_pos]
  have c (u : ℤ) : infDist (site i b g u) (track i b h) ≤ unit/2 := by rw [eq]; exact a u
  exact (track_overlap pos (a 0) (a n) (c 0) (c n) far).2

end Engel.Cayley
