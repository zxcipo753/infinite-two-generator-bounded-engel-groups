module

public import Engel.TightPoints

@[expose] public section

namespace Engel.Cayley
open FreeGroup

noncomputable def vertex (x : Words) : Point where
  f := (span · x)
  tri a b := by rw [span_comm b x]; exact span_tri a x b
  active := ⟨x,x,fun _ => Or.inl (by rw [span_self,add_zero])⟩

theorem vertex_left (x : Words) (p : Point) : dist (vertex x) p = p.f x := by
  obtain ⟨i,h⟩ := (vertex x).attain p
  have l := (vertex x).bound p x
  change p.f i - span i x = _ at h
  change p.f x - span x x ≤ _ at l
  linarith [span_self x,p.lip i x]

theorem vertex_right (p : Point) (x : Words) : dist p (vertex x) = p.f x := by
  rw [dist_comm,vertex_left]

theorem vertex_dist (x y : Words) : dist (vertex x) (vertex y) = span x y :=
  vertex_left _ _

theorem vertex_inj : Function.Injective vertex := by
  intro x y e
  apply span_zero.mp
  rw [← vertex_dist,e,dist_self]

/-- Every pair, including a pair of interior points, is on a vertex segment. -/
theorem extended (p q : Point) :
    ∃ x y, dist (vertex x) (vertex y) = dist (vertex x) p + dist p q + dist q (vertex y) := by
  simp only [vertex_dist]
  simp only [vertex_left,vertex_right]
  exact p.supports q

theorem interpolate (a b : Words) (t : ℝ) (l : 0 ≤ t) (r : t ≤ span a b) :
    ∃ p : Point, p.f a = t ∧ p.f b = span a b-t := by
  let f := fun x => max (span x a - t) (span x b - (span a b-t))
  have i : f a = t := by unfold f; rw [span_self,max_eq_right (by linarith)]; ring
  have j : f b = span a b-t := by
    unfold f; rw [span_self,span_comm b a,max_eq_left (by linarith)]
  have h (x y) : span x y ≤ f x + f y := by
    have c (u) : span u a - t ≤ f u := le_max_left _ _
    have d (u) : span u b - (span a b-t) ≤ f u := le_max_right _ _
    rcases le_max_iff.mp (span_four x y a b) with e|e
    · linarith [c x,d y]
    linarith [d x,c y,span_comm y a]
  refine ⟨⟨f,h,⟨a,b,?_⟩⟩,i,j⟩
  intro x
  rw [i,j]
  unfold f
  rcases le_total (span x a - t) (span x b - (span a b-t)) with e|e
  · right; rw [max_eq_right e]; ring
  left; rw [max_eq_left e]; ring

theorem vertex_segment (a b : Words) (t : ℝ) (l : 0 ≤ t) (r : t ≤ dist (vertex a) (vertex b)) :
    ∃ p : Point, dist (vertex a) p = t ∧ dist p (vertex b) = dist (vertex a) (vertex b)-t := by
  rw [vertex_dist] at r
  simp only [vertex_dist]
  simp only [vertex_left,vertex_right]
  exact interpolate a b t l r

theorem segments (p q : Point) (t : ℝ) (l : 0 ≤ t) (r : t ≤ dist p q) :
    ∃ v, dist p v = t ∧ dist v q = dist p q-t := by
  obtain ⟨a,b,e⟩ := extended p q
  have u := dist_nonneg (x := vertex a) (y := p)
  have w := dist_nonneg (x := q) (y := vertex b)
  obtain ⟨v,h,k⟩ := vertex_segment a b (dist (vertex a) p+t) (by linarith) (by linarith)
  have cut (x y p v : Point) (i : dist x p + dist p y = dist x y)
      (j : dist x v + dist v y = dist x y) (l : dist x p ≤ dist x v) :
      dist p v = dist x v-dist x p := by
    rcases le_max_iff.mp (p.four v x y) with a|a <;>
      linarith [dist_triangle x p v,dist_comm p x,dist_comm v y,dist_comm v x]
  have m := dist_triangle (vertex a) p (vertex b)
  have n := dist_triangle p q (vertex b)
  have o := dist_triangle (vertex a) q (vertex b)
  have g := dist_triangle (vertex a) p q
  refine ⟨v,?_,?_⟩
  · linarith [cut (vertex a) (vertex b) p v (by linarith) (by linarith) (by linarith)]
  linarith [cut (vertex a) (vertex b) v q (by linarith) (by linarith) (by linarith)]

end Engel.Cayley
