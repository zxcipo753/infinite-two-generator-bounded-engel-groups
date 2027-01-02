module

public import Engel.InitialTree

@[expose] public section

namespace Engel
variable {X : Type} [MetricSpace X] {x y z p q : X} {s t r : ℝ}

structure Preferred (X : Type) [MetricSpace X] where
  H : X → X → Set X
  short : ∀ {x y p}, dist x y ≤ 1/1000 → p ∈ H x y → dist x p ≤ 50
  split : ∀ {x y p}, p ∈ H x y → ∀ z, ∃ q, dist p q ≤ 50 ∧ (q ∈ H x z ∨ q ∈ H z y)
  cut : ∀ x y : X, ∀ s ε, 0 ≤ s → s ≤ dist x y → 0 < ε → ∃ z, dist x z ≤ s ∧ dist z y ≤ dist x y-s+ε
  sweep : ∀ x y, ∀ t, 0 ≤ t → t ≤ dist x y → ∃ p ∈ H x y, |dist x p-t| ≤ 50

namespace Preferred
variable (A : Preferred X)

theorem inherit_left (h : gp x z q ≤ r) (a : dist p q ≤ s)
    (b : dist x z + dist z y ≤ dist x y+t) :
    gp x y p ≤ r+s+t := by
  unfold gp at *
  linarith [dist_triangle p q x,dist_triangle p q y,dist_triangle q z y,
    dist_triangle x z y,dist_comm z y]

theorem inherit_right (h : gp z y q ≤ r) (a : dist p q ≤ s)
    (b : dist x z + dist z y ≤ dist x y+t) :
    gp x y p ≤ r+s+t := by
  rw [gp_comm]
  rw [gp_comm] at h
  exact inherit_left h a (by linarith [dist_comm y z,dist_comm z x,dist_comm x y])

theorem step (m : p ∈ A.H x y) (sz : dist x y ≤ 2*t-1/10000)
    (ind : ∀ x y p, dist x y ≤ t → p ∈ A.H x y → gp x y p ≤ r) :
    gp x y p ≤ r+51 := by
  by_cases h : dist x y ≤ t
  · linarith [ind _ _ _ h m]
  have e₀ := dist_nonneg (x := x) (y := y)
  obtain ⟨z,l,u⟩ := A.cut x y ((dist x y)/2) (1/20000) (by linarith) (by linarith) (by norm_num)
  obtain ⟨q,e,i|i⟩ := A.split m z
  · exact (inherit_left (ind _ _ _ (by linarith) i) e (t := 1) (by linarith)).trans (by linarith)
  exact (inherit_right (ind _ _ _ (by linarith) i) e (t := 1) (by linarith)).trans (by linarith)

theorem crude (n : ℕ) (sz : dist x y ≤ ((2:ℝ)^n+1)/10000) (m : p ∈ A.H x y) :
    gp x y p ≤ 50+51*n := by
  induction n generalizing x y p with
  | zero =>
    rw [pow_zero] at sz
    have a := A.short (by linarith : dist x y ≤ 1/1000) m
    rw [gp,Nat.cast_zero]
    linarith [dist_comm p x,dist_triangle p x y]
  | succ n ih =>
    rw [pow_succ] at sz
    push_cast
    exact (A.step m (t := (2^n+1)/10000) (by linarith)
      (fun _ _ _ h k => ih h k)).trans (by linarith)

end Preferred
end Engel
