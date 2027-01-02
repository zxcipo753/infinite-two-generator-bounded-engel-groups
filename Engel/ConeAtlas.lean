module

public import Engel.PreferredHyperbolic

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

/-- Coordinates for routing paths across a family of attached cones. -/
structure Atlas (X Z I : Type) [MetricSpace X] [MetricSpace Z] (D R : ℝ) where
  tiny : 0 < D ∧ D ≤ 0.000001
  radius : 1 ≤ R
  hyp : Hyperbolic X D
  seg : Segments X
  cut : ∀ x y : Z, ∀ s ε, 0 ≤ s → s ≤ dist x y → 0 < ε → ∃ z, dist x z ≤ s ∧ dist z y ≤ dist x y-s+ε
  C : I → Set X
  qc : ∀ i, ∀ x ∈ C i, ∀ y ∈ C i, ∀ z, ∃ w ∈ C i, dist z w ≤ gp x y z + 3*D
  separate : ∀ i j, ∀ x y : X, (∀ k ∈ ({i,j} : Set I), ∀ z ∈ ({x,y} : Set X),
    ∃ w ∈ C k, dist z w ≤ 5*D) → 0.01 < dist x y → i = j
  base : X → Z
  lip : ∀ x y, dist (base x) (base y) ≤ dist x y
  sh : Z → X
  foot : I → Z → X
  mem : ∀ i p, foot i p ∈ C i
  gate : ∀ i p, ∀ y ∈ C i, gp (sh p) y (foot i p) ≤ 10*D
  top : I → Z → ℝ
  top_bd : ∀ i p, top i p ≤ R
  own : ∀ i p, top i p < R → sh p = foot i p
  unique : ∀ i j p, top i p < R → top j p < R → i = j
  ray : I → Z → ℝ → Z
  rim : ∀ i p, ray i p R = base (foot i p)
  radial : ∀ i p, ∀ s t, 0 ≤ s → s ≤ R → 0 ≤ t → t ≤ R → dist (ray i p s) (ray i p t) ≤ |s-t|
  cover : ∀ p, (p = base (sh p) ∧ ∀ i, top i p = R) ∨ ∃ i, top i p < R ∧ ray i p (top i p) = p
  meet : I → Z → Z → ℝ
  symm : ∀ i p q, meet i p q = meet i q p
  bounds : ∀ i p q, 0 ≤ meet i p q ∧ meet i p q ≤ top i p
  link : ∀ i p q u, min (meet i p u) (meet i q u) - 3 ≤ meet i p q
  join : ∀ i p q t, 0 ≤ t → t ≤ meet i p q → dist (ray i p t) (ray i q t) ≤ 12
  nearby : ∀ i p q, R-1 ≤ top i p → R-1 ≤ top i q → dist (foot i p) (foot i q) ≤ 3 →
    R-6 ≤ meet i p q
  short : ∀ p q, dist p q ≤ 1/1000 →
    (dist (sh p) (sh q) ≤ 0.1 ∧ dist p (base (sh p)) ≤ 1 ∧
      ∀ i, R-1 ≤ top i p ∧ R-1 ≤ top i q) ∨
    ∃ i, top i p < R ∧ top i q < R ∧ ray i p (top i p) = p ∧
      top i p-meet i p q ≤ 1 ∧ top i q-meet i p q ≤ 1

end Engel.Cone
