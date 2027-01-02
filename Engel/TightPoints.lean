module

public import Engel.WordTree

@[expose] public section

namespace Engel.Cayley
open FreeGroup

/-- Distance profiles of points on the edges of the geometric tree.
Two vertices suffice to witness all tight constraints. -/
@[ext]
structure Point where
  f : Words → ℝ
  tri : ∀ x y, span x y ≤ f x + f y
  active : ∃ i j, ∀ x, span x i = f x + f i ∨ span x j = f x + f j

namespace Point
variable (p q r : Point)

theorem nn (x) : 0 ≤ p.f x := by linarith [p.tri x x,span_self x]

theorem tight (x) : ∃ y, span x y = p.f x + p.f y := by
  obtain ⟨i,j,h⟩ := p.active
  exact (h x).elim (fun a => ⟨i,a⟩) (fun a => ⟨j,a⟩)

theorem lip (x y) : p.f x ≤ span x y + p.f y := by
  obtain ⟨z,e⟩ := p.tight x
  linarith [p.tri y z,span_tri x y z]

theorem cross (x : Words) : ∃ y, q.f x - p.f x ≤ p.f y - q.f y := by
  obtain ⟨y,e⟩ := q.tight x
  exact ⟨y,by linarith [p.tri x y]⟩

theorem peak : ∃ x, ∀ y, q.f y - p.f y ≤ q.f x - p.f x := by
  obtain ⟨i,j,h⟩ := p.active
  have bound (y) : q.f y - p.f y ≤ max (q.f i - p.f i) (q.f j - p.f j) := by
    obtain ⟨z,k⟩ := p.cross q y
    rcases h z with e|e
    · exact le_max_of_le_left (by linarith [q.tri z i])
    exact le_max_of_le_right (by linarith [q.tri z j])
  rcases le_total (q.f i - p.f i) (q.f j - p.f j) with a|a
  · exact ⟨j,fun y => (bound y).trans (max_eq_right a).le⟩
  exact ⟨i,fun y => (bound y).trans (max_eq_left a).le⟩

noncomputable instance pointDist : Dist Point where
  dist p q := q.f (p.peak q).choose - p.f (p.peak q).choose

theorem bound (x) : q.f x - p.f x ≤ dist p q := (p.peak q).choose_spec x

theorem attain : ∃ x, q.f x - p.f x = dist p q := ⟨_,rfl⟩

theorem symm_le : dist p q ≤ dist q p := by
  obtain ⟨x,e⟩ := p.attain q
  obtain ⟨y,h⟩ := p.cross q x
  exact e.symm.le.trans (h.trans (q.bound p y))

theorem distance_symm : dist p q = dist q p := le_antisymm (p.symm_le q) (q.symm_le p)

noncomputable instance pointMetric : MetricSpace Point where
  dist := dist
  dist_self a := by obtain ⟨x,e⟩ := a.attain a; rw [← e,sub_self]
  dist_comm := distance_symm
  dist_triangle a b c := by
    obtain ⟨x,e⟩ := a.attain c
    linarith [a.bound b x,b.bound c x]
  eq_of_dist_eq_zero := by
    intro a b h
    apply Point.ext
    funext x
    linarith [a.bound b x,b.bound a x,a.distance_symm b]

theorem supports : ∃ x y, span x y = p.f x + dist p q + q.f y := by
  obtain ⟨x,e⟩ := p.attain q
  obtain ⟨y,f⟩ := q.tight x
  exact ⟨x,y,by linarith⟩

theorem route (x y) : span x y ≤ p.f x + dist p q + q.f y := by
  linarith [p.bound q x,q.tri x y]

theorem four (s : Point) :
    dist p q + dist r s ≤ max (dist p r + dist q s) (dist p s + dist r q) := by
  obtain ⟨x,y,a⟩ := p.supports q
  obtain ⟨z,w,b⟩ := r.supports s
  rcases le_max_iff.mp (span_four x y z w) with h|h
  · exact le_max_of_le_left (by linarith [p.route r x z,q.route s y w])
  exact le_max_of_le_right (by linarith [p.route s x w,r.route q z y])

theorem hyp : Hyperbolic Point 0 := by
  intro x y z o
  unfold gp
  rcases le_max_iff.mp (x.four y z o) with h|h
  · rw [sub_zero]
    exact min_le_iff.mpr (Or.inl (by linarith [dist_comm z o,dist_comm y o]))
  rw [sub_zero]
  exact min_le_iff.mpr (Or.inr (by linarith [dist_comm z o,dist_comm x o,dist_comm y z]))

end Point
end Engel.Cayley
