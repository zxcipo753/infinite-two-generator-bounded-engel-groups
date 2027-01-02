module

public import Engel.Shifts

@[expose] public section

namespace Engel
variable {X : Type} [MetricSpace X] {D q : ℝ} {z : ℕ → X} {k : ℕ}

/-- Find a step witnessing proximity of an arbitrary observation to
the whole path. Neither end step needs a lower length bound. -/
theorem Broken.witness (h : Broken z k q D) (pos : 0 < k) (p : X) :
    ∃ i < k, gp (z i) (z (i+1)) p ≤ gp (z 0) (z k) p + q + 4*D := by
  classical
  let b := gp (z 0) (z k) p
  have ex : ∃ j, gp (z 0) (z j) p ≤ b+D :=
    ⟨k,le_add_of_nonneg_right h.delta⟩
  have first := Nat.find_spec ex
  have le := Nat.find_min' ex (m := k) (show gp (z 0) (z k) p ≤ b+D from
    le_add_of_nonneg_right h.delta)
  by_cases t : Nat.find ex = 0
  · rw [t] at first
    refine ⟨0,pos,?_⟩
    unfold b gp at first
    rw [dist_self] at first
    unfold gp
    linarith [h.bound,h.delta,dist_triangle p (z 0) (z (0+1))]
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero t
  have prev := Nat.find_min ex (m := i) (by omega)
  rw [hi] at first le
  have side : gp (z k) (z i) p ≤ b+D := by
    have u := h.hyp (z 0) (z k) (z i) p
    rw [sub_le_iff_le_add,min_le_iff] at u
    exact u.resolve_left prev
  have mid := h.vertex (Nat.zero_le i) (by omega : i ≤ k) le_rfl
  refine ⟨i,le,?_⟩
  unfold b gp at first side
  unfold gp at mid ⊢
  linarith [dist_triangle (z 0) (z i) (z (i+1)),dist_comm (z i) (z 0),dist_comm (z k) (z i)]

end Engel
