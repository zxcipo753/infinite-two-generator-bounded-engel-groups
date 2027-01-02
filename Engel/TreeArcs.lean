module

public import Engel.PeriodicLabels

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {g h : Words} {a c k : ℤ} {x y z p q : Point}

theorem arc_left (p q : Point) : p ∈ arc p q := by
  change dist _ _ + _ = _
  rw [dist_self,zero_add]

theorem arc_right (p q : Point) : q ∈ arc p q := by
  change dist _ _ + dist _ _ = _
  rw [dist_self,add_zero]

theorem arc_rev (h : z ∈ arc x y) : z ∈ arc y x := by
  change dist y z + dist z x = dist y x
  rw [dist_comm y z,dist_comm z x,dist_comm y x,add_comm]
  exact h

theorem arc_sub (a : p ∈ arc x y) (b : q ∈ arc x y) : arc p q ⊆ arc x y := by
  intro r h
  change dist p r + dist r q = dist p q at h
  have l : dist x p + dist p y = dist x y := a
  have k : dist x q + dist q y = dist x y := b
  change dist x r + dist r y = dist x y
  rcases le_total (dist x p) (dist x q) with t|t
  · linarith [between _ _ _ _ a b t,dist_triangle x r y,dist_triangle x p r,dist_triangle r q y]
  linarith [between _ _ _ _ b a t,dist_triangle x r y,dist_triangle x q r,dist_triangle r p y,
    dist_comm p q,dist_comm p r,dist_comm q r]

theorem arc_cut (h : p ∈ arc x y) (z : Point) (hz : z ∈ arc x y) :
    z ∈ arc x p ∨ z ∈ arc p y := by
  rcases le_total (dist x z) (dist x p) with t|t
  · left; change dist _ _ + dist _ _ = _; rw [between _ _ _ _ hz h t]; ring
  right; change dist _ _ + dist _ _ = _
  rw [between _ _ _ _ h hz t]
  linarith [show dist x p + dist p y = _ from h,show dist x z + dist z y = _ from hz]

theorem arc_isClosed (x y : Point) : IsClosed (arc x y) := (arc_compact x y).isClosed

theorem arc_move (g : Words) (h : z ∈ arc x y) : g • z ∈ arc (g • x) (g • y) := by
  change dist _ _ + dist _ _ = dist _ _
  rw [shift_iso,shift_iso,shift_iso]
  exact h

theorem arc_trim (m : z ∈ arc x y) (l : dist x p < dist x z) (r : dist y q < dist y z) :
    z ∈ arc p q := by
  have d : dist x z + dist z y = dist x y := m
  have t : dist p z + dist z y = dist p y := by
    rcases le_max_iff.mp (x.four y p z) with h|h <;>
      linarith [dist_triangle p z y,dist_nonneg (x := p) (y := z),dist_comm y z]
  change dist p z + dist z q = dist p q
  rcases le_max_iff.mp (p.four y z q) with h|h <;>
    linarith [dist_triangle p z q,dist_nonneg (x := z) (y := q),dist_comm y z]

end Engel.Cayley
