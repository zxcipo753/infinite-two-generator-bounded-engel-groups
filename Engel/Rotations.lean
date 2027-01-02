module

public import Engel.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! Algebra of aligned rotations, Section 4.4. -/
namespace Engel
open Subgroup
variable {G K : Type*} [Group G] [Field K]

def rotation (a h : G) (i : ℕ) := a^(i+1) * W a h i * a * (a^i)⁻¹

theorem rotation_step (a h : G) (i : ℕ) :
    rotation a h (i+1) = a * rotation a h i * a * (rotation a h i)⁻¹ * a := by
  unfold rotation
  rw [W,pow_succ' a (i+1),pow_succ' a i]
  group

theorem rotation_product (a h : G) (i : ℕ) :
    rotation a h (i+2) * rotation a h i =
      a * (rotation a h (i+1) * rotation a h i) * a⁻¹ := by
  rw [rotation_step, rotation_step]
  group

theorem square_identity (x y z : G) :
    (y*x) * (z*x)⁻¹ * (z*y) = y^2 := by rw [pow_two]; group

theorem odd_root {x : G} (S : Subgroup G) {p : ℕ} (hp : Odd p)
    (hx : x^p = 1) (hs : x^2 ∈ S) : x ∈ S := by
  obtain ⟨m,rfl⟩ := hp
  have ht := S.pow_mem hs (m+1)
  rw [← pow_mul,show 2*(m+1) = (2*m+1)+1 by omega, pow_succ,hx,one_mul] at ht
  exact ht

theorem central_coordinate [NeZero (2 : K)] {x y z : ℕ → K} {i : ℕ}
    (a : z i + z (i+1) = -(x i + x (i+1)) * y i)
    (b : z (i+1) + z (i+2) = -(x (i+1) + x (i+2)) * y (i+1))
    (d : z i + z (i+2) = 2*x i*y i)
    (e : y (i+1) = -y i) (f : x (i+2) = -x i) :
    z i = (x i - x (i+1))*y i := by
  rw [e,f] at b
  apply mul_left_cancel₀ (two_ne_zero (α := K))
  linear_combination a - b + d

/-- The five-term Heisenberg calculation over every field of odd characteristic. -/
theorem coordinates [NeZero (2 : K)] (x y z : ℕ → K)
    (adj : ∀ i < 4, y (i+1) = -y i ∧ z i + z (i+1) = -(x i + x (i+1))*y i)
    (skip : ∀ i < 3, x (i+2) = -x i ∧ z i + z (i+2) = 2*x i*y i) :
    y 0 = 0 ∨ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := by
  have ce (i : ℕ) (hi : i < 3) : z i = (x i - x (i+1))*y i :=
    central_coordinate (adj i (by omega)).2 (adj (i+1) (by omega)).2
      (skip i hi).2 (adj i (by omega)).1 (skip i hi).1
  have zero (i : ℕ) (hi : i < 2) : (x i - x (i+1))*y i = 0 := by
    have h := (adj i (by omega)).2
    rw [ce i (by omega),ce (i+1) (by omega),(adj i (by omega)).1,(skip i (by omega)).1] at h
    linear_combination h
  by_cases h : y 0 = 0
  · exact Or.inl h
  have h₁ : y 1 ≠ 0 := by rw [(adj 0 (by decide)).1]; exact neg_ne_zero.mpr h
  have e₀ : x 0 = x 1 := sub_eq_zero.mp ((mul_eq_zero.mp (zero 0 (by decide))).resolve_right h)
  have e₁ : x 1 = x 2 := sub_eq_zero.mp ((mul_eq_zero.mp (zero 1 (by decide))).resolve_right h₁)
  have e₂ : x 2 = -x 0 := (skip 0 (by decide)).1
  have hx : x 0 = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination e₀ + e₁ + e₂
  exact Or.inr ⟨hx,e₀.symm.trans hx,e₁.symm.trans (e₀.symm.trans hx)⟩

/-- A coordinate homomorphism to the Heisenberg group, with trivial
kernel on each indicated axis. -/
structure Chart (G K : Type*) [Group G] [Field K] (X Y : Subgroup G) where
  x : G → K
  y : G → K
  z : G → K
  mx : ∀ a b, x (a*b) = x a + x b
  my : ∀ a b, y (a*b) = y a + y b
  mz : ∀ a b, z (a*b) = z a + z b + x a*y b - y a*x b
  horizontal : ∀ a ∈ X, y a = 0 ∧ z a = 0 ∧ (x a = 0 → a = 1)
  vertical : ∀ a ∈ Y, x a = 0 ∧ z a = 0 ∧ (y a = 0 → a = 1)

/-- The noncommuting branch after projection. Here indices 0 through 4
are the images of the paper's s₁ through s₅. -/
theorem heisenberg_obstruction [NeZero (2 : K)] {X Y : Subgroup G}
    (h : Chart G K X Y) (s : ℕ → G) {p : ℕ} (hp : Odd p) (hs : (s 1)^p = 1)
    (u : ∀ i < 4, s (i+1) * s i ∈ X) (v : ∀ i < 3, s (i+2) * s i ∈ Y) :
    s 1 ∈ X ∨ s 1 ∈ Y := by
  let x := h.x ∘ s
  let y := h.y ∘ s
  let z := h.z ∘ s
  have adj (i : ℕ) (hi : i < 4) :
      y (i+1) = -y i ∧ z i + z (i+1) = -(x i + x (i+1))*y i := by
    obtain ⟨hy,hz,_⟩ := h.horizontal _ (u i hi)
    rw [h.my] at hy
    rw [h.mz, eq_neg_of_add_eq_zero_left hy] at hz
    refine ⟨eq_neg_of_add_eq_zero_left hy,?_⟩
    dsimp [x,y,z]
    linear_combination hz
  have skip (i : ℕ) (hi : i < 3) :
      x (i+2) = -x i ∧ z i + z (i+2) = 2*x i*y i := by
    obtain ⟨hx,hz,_⟩ := h.vertical _ (v i hi)
    rw [h.mx] at hx
    have hy : y (i+2) = y i := by rw [(adj (i+1) (by omega)).1,(adj i (by omega)).1,neg_neg]
    change h.y (s (i+2)) = h.y (s i) at hy
    rw [h.mz, eq_neg_of_add_eq_zero_left hx,hy] at hz
    refine ⟨eq_neg_of_add_eq_zero_left hx,?_⟩
    dsimp [x,y,z]
    linear_combination hz
  rcases coordinates x y z adj skip with hz | ⟨h₀,h₁,h₂⟩
  · have hy : y 2 = 0 := by rw [(adj 1 (by decide)).1,(adj 0 (by decide)).1,hz,neg_zero,neg_zero]
    have hv := (h.vertical _ (v 0 (by decide))).2.2 (by
      rw [h.my]; exact (congrArg₂ (· + ·) hy hz).trans (zero_add _))
    left
    apply odd_root X hp hs
    rw [← square_identity (s 0) (s 1) (s 2), hv,inv_one,mul_one]
    exact X.mul_mem (u 0 (by decide)) (u 1 (by decide))
  · have hu := (h.horizontal _ (u 0 (by decide))).2.2 (by
      rw [h.mx]; exact (congrArg₂ (· + ·) h₁ h₀).trans (zero_add _))
    have hu' := (h.horizontal _ (u 1 (by decide))).2.2 (by
      rw [h.mx]; exact (congrArg₂ (· + ·) h₂ h₁).trans (zero_add _))
    right
    apply odd_root Y hp hs
    rw [← square_identity (s 0) (s 1) (s 2),hu,hu',one_mul,mul_one]
    exact Y.inv_mem (v 0 (by decide))

end Engel
