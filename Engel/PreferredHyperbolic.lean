module

public import Engel.PreferredBound

@[expose] public section

namespace Engel
variable {X : Type} [MetricSpace X] {x y z p q : X} {s t r : ℝ}

namespace Preferred
variable (A : Preferred X)

theorem bound (m : p ∈ A.H x y) : gp x y p ≤ 4000 := by
  obtain ⟨n,h⟩ := exists_nat_gt (dist x y)
  suffices u : ∀ n : ℕ, ∀ x y p, dist x y ≤ n*100 → p ∈ A.H x y → gp x y p ≤ 4000 by
    exact u n x y p (by linarith [Nat.cast_nonneg (α := ℝ) n]) m
  intro n
  induction n with
  | zero =>
    intro x y p h m
    norm_num at h
    exact (A.crude 0 (by rw [h,dist_self]; norm_num) m).trans (by norm_num)
  | succ n ih =>
    intro x y p h m
    exact A.improve m (by push_cast at h; linarith) ih

theorem side (m : p ∈ A.H x y) (h : |dist x p-t| ≤ 50) (z : X) :
    dist p z ≤ max (dist x z-t) (dist y z-(dist x y-t)) + 8250 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  obtain ⟨q,l,r|r⟩ := A.split m z
  · have u := A.bound r
    unfold gp at u
    linarith [dist_triangle p q z,dist_triangle x q p,dist_comm x q,dist_comm p q,
      le_max_left (dist x z-t) (dist y z-(dist x y-t))]
  have u := A.bound r
  unfold gp at u
  linarith [dist_triangle p q z,dist_triangle x p y,dist_triangle p q y,dist_comm z y,
    le_max_right (dist x z-t) (dist y z-(dist x y-t))]

include A in
theorem hyperbolic : Hyperbolic X (10^5) := by
  intro x y z o
  let t := (dist x y+dist x z-dist y z)/2
  have lo : 0 ≤ t := by unfold t; linarith [dist_triangle y x z,dist_comm x y]
  have hi : t ≤ dist x y := by unfold t; linarith [dist_triangle x y z]
  obtain ⟨p,m,l⟩ := A.sweep _ _ t lo hi
  have a := A.side m l z
  have b := A.side m l o
  rw [max_eq_left (by unfold t; linarith : dist y z-(dist x y-t) ≤ dist x z-t)] at a
  have k := dist_triangle z p o
  rw [dist_comm z p,dist_comm z o] at k
  unfold gp
  rw [sub_le_iff_le_add,min_le_iff]
  rcases le_total (dist x o-t) (dist y o-(dist x y-t)) with h|h
  · rw [max_eq_right h] at b
    left; unfold t at *; linarith [dist_comm o y]
  rw [max_eq_left h] at b
  right; unfold t at *; linarith [dist_comm o x]

end Preferred
end Engel
