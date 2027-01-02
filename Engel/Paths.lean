module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Section 5.1. Only the inner steps need a length bound. The metric
part does not assume geodesicity. -/
namespace Engel
open Finset

variable {X : Type*} [MetricSpace X] {D q : ℝ}

noncomputable def gp (x y o : X) : ℝ := (dist o x + dist o y - dist x y) / 2

def Hyperbolic (X : Type*) [MetricSpace X] (D : ℝ) : Prop :=
  ∀ x y z o : X, min (gp x z o) (gp y z o) - D ≤ gp x y o

theorem gp_comm (x y o : X) : gp x y o = gp y x o := by
  unfold gp
  rw [dist_comm x y, add_comm (dist o x)]

theorem gp_side (x y z : X) : gp x y z + gp x z y = dist y z := by
  unfold gp
  rw [dist_comm z x, dist_comm y x, dist_comm z y]
  linarith

theorem gp_turn (h : Hyperbolic X D) {x y z o : X} {b : ℝ}
    (h₁ : gp x y o ≤ b) (h₂ : b + D < gp x z o) : gp y z o ≤ b + D := by
  rcases le_total (gp x z o) (gp y z o) with he | he
  · have hm := h x y z o
    rw [min_eq_left he] at hm
    linarith
  · have hm := h x y z o
    rw [min_eq_right he] at hm
    linarith

/-- A chord meets every distance level between its ends by a point
realizing equality in the triangle inequality. -/
def Chord (x y : X) (S : Set X) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ dist x y → ∃ w ∈ S, dist x w = r ∧ dist w y = dist x y - r

theorem chord_point (h : Hyperbolic X D) {x y : X} {S : Set X}
    (hs : Chord x y S) (z : X) : ∃ w ∈ S, dist z w ≤ gp x y z + 2*D := by
  have h₁ : 0 ≤ gp y z x := by unfold gp; linarith [dist_triangle_left y z x, dist_comm y x]
  have h₂ : gp y z x ≤ dist x y := by unfold gp; linarith [dist_triangle x y z]
  obtain ⟨w,hw,ha,hb⟩ := hs _ h₁ h₂
  have he : gp w y x = gp y z x := by
    unfold gp at *
    linarith
  have hh := h z w y x
  rw [he, gp_comm z y x, min_self] at hh
  refine ⟨w,hw,?_⟩
  unfold gp at *
  linarith [dist_comm z x, dist_comm z y]

/-- Finite chain indexed from zero through k. -/
structure Broken (z : ℕ → X) (k : ℕ) (q D : ℝ) : Prop where
  delta : 0 ≤ D
  bound : 0 ≤ q
  hyp : Hyperbolic X D
  turn : ∀ i, i+2 ≤ k → gp (z i) (z (i+2)) (z (i+1)) ≤ q
  long : ∀ i, 0 < i → i+1 < k → 2*q + 4*D < dist (z i) (z (i+1))

namespace Broken
variable {z : ℕ → X} {k : ℕ} (h : Broken z k q D)
include h

theorem forward {i j : ℕ} (hij : i < j) (hj : j < k) :
    gp (z i) (z (j+1)) (z j) ≤ q + D := by
  induction j, hij using Nat.le_induction with
  | base => exact (h.turn i hj).trans (le_add_of_nonneg_right h.delta)
  | succ j hij ih =>
    rw [gp_comm]
    apply gp_turn h.hyp (h.turn j hj)
    have hp := gp_side (z i) (z j) (z (j+1))
    rw [gp_comm (z j) (z i)]
    linarith [h.long j (by omega) hj, ih (by omega), h.delta, h.bound]

theorem backward {i j : ℕ} (hij : i+1 < j) (hj : j ≤ k) :
    gp (z i) (z j) (z (i+1)) ≤ q + D := by
  generalize he : j - (i+2) = d
  induction d generalizing i with
  | zero =>
    have heq : j = i+2 := by omega
    subst j
    exact (h.turn _ hj).trans (le_add_of_nonneg_right h.delta)
  | succ d ih =>
    specialize ih (i := i+1) (by omega) (by omega)
    have ht := h.turn i (by omega)
    rw [gp_comm] at ht
    apply gp_turn h.hyp ht
    have hp := gp_side (z j) (z (i+2)) (z (i+1))
    rw [gp_comm (z j) (z (i+1)), dist_comm (z (i+2)) (z (i+1))] at hp
    rw [gp_comm (z (i+2)) (z j)]
    linarith [h.long (i+1) (by omega) (by omega), h.delta, h.bound]

theorem vertex {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ k) :
    gp (z i) (z l) (z j) ≤ q + 2*D := by
  have hd := h.delta
  have hq := h.bound
  rcases hij.eq_or_lt with rfl | hij
  · simp only [gp, dist_self, zero_add, sub_self, zero_div]; linarith
  rcases hjl.eq_or_lt with rfl | hjl
  · rw [gp_comm]; simp only [gp, dist_self, zero_add, sub_self, zero_div]; linarith
  by_cases he : j+1 = l
  · subst l; linarith [h.forward hij hl]
  have hu := h.forward hij (by omega)
  rw [gp_comm] at hu
  rw [show q + 2*D = q+D+D by linarith]
  apply gp_turn h.hyp hu
  have hp := gp_side (z l) (z (j+1)) (z j)
  rw [gp_comm (z l) (z j), dist_comm (z (j+1)) (z j)] at hp
  rw [gp_comm (z (j+1)) (z l)]
  linarith [h.backward (i := j) (j := l) (by omega) hl, h.long j (by omega) (by omega)]

theorem distance {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    (∑ r ∈ Ico i j, dist (z r) (z (r+1))) - 2*(q+D)*((j:ℝ)-i-1) ≤ dist (z i) (z j) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    rw [sum_Ico_succ_top (by omega : i ≤ j), Nat.cast_succ]
    have ht := h.forward hij hj
    unfold gp at ht
    linarith [ih (by omega), dist_comm (z j) (z i)]

theorem proximity {i j l : ℕ} (hij : i ≤ j) (hjl : j ≤ l) (hl : l ≤ k)
    {S : Set X} (hs : Chord (z i) (z l) S) :
    ∃ w ∈ S, dist (z j) w ≤ q + 10*D := by
  obtain ⟨w,hw,hd⟩ := chord_point h.hyp hs (z j)
  exact ⟨w,hw,by linarith [h.vertex hij hjl hl, h.delta]⟩

end Broken
end Engel
