module

public import Engel.JordanZero

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

structure Cube (D : Module.End (ZMod p) L) : Prop where
  deriv : ∀ a b, D ⁅a,b⁆ = ⁅D a,b⁆ + ⁅a,D b⁆
  nil : ∀ a, D (D (D a)) = 0
  big : 3 < p

namespace Cube
variable (h : Cube D)
include h

theorem expand (a b : L) : D (D ⁅a,b⁆) =
    ⁅D (D a),b⁆ + ⁅D a,D b⁆ + (⁅D a,D b⁆ + ⁅a,D (D b)⁆) := by
  rw [h.deriv,map_add,h.deriv,h.deriv]

theorem symmetry (a b : L) : ⁅D a,D (D b)⁆ = ⁅D b,D (D a)⁆ := by
  have e := h.nil ⁅a,b⁆
  rw [h.expand] at e
  simp only [map_add,h.deriv,h.nil,zero_lie,lie_zero,zero_add,add_zero] at e
  apply sub_eq_zero.mp
  apply natural_cancel (p := p) (n := 3) (by decide) h.big
  rw [← lie_skew (D b),sub_neg_eq_add]
  calc
    _ = ⁅D (D a),D b⁆ + (⁅D (D a),D b⁆ + ⁅D a,D (D b)⁆) +
        (⁅D (D a),D b⁆ + ⁅D a,D (D b)⁆ + ⁅D a,D (D b)⁆) := by
      simp only [succ_nsmul,one_smul]
      abel
    _ = _ := e

theorem abelian (a : L) {b} (hb : b ∈ level D 2) : ⁅D (D a),b⁆ = 0 := by
  obtain ⟨v,rfl⟩ := hb
  change ⁅D (D a),D (D v)⁆ = 0
  rw [h.symmetry,h.nil,lie_zero]

theorem fixed {b} (hb : b ∈ level D 2) : D b = 0 := by
  obtain ⟨v,rfl⟩ := hb
  exact h.nil v

theorem product (a b : L) : D (D ⁅b,D a⁆) = ⁅D a,D (D b)⁆ := by
  rw [h.expand,h.nil,lie_zero,add_zero,h.symmetry b a,← lie_skew (D (D b)) (D a)]
  abel

theorem stable (a : L) {b} (hb : b ∈ level D 2) : ⁅D a,b⁆ ∈ level D 2 := by
  obtain ⟨v,rfl⟩ := hb
  exact ⟨_,h.product a v⟩

theorem auxiliary (a : L) : D ⁅a,D a⁆ = ⁅a,D (D a)⁆ := by
  rw [h.deriv,lie_self,zero_add]

theorem three (a : L) :
    D (D ⁅a,⁅a,D a⁆⁆) = (3:ℕ) • ⁅D a,D ⁅a,D a⁆⁆ := by
  rw [h.expand,h.product,h.auxiliary,leibniz_lie (D a) a (D (D a)),
    ← lie_skew (D a) a,neg_lie,← lie_skew (D (D a)) ⁅a,D a⁆]
  abel

theorem jordan (a : L) {v} (hv : v ∈ level D 2) :
    ⁅D a,⁅D ⁅a,D a⁆,v⁆⁆ = ⁅D ⁅a,D a⁆,⁅D a,v⁆⁆ := by
  have e := h.abelian ⁅a,⁅a,D a⁆⁆ hv
  rw [h.three,nsmul_lie,lie_lie] at e
  exact sub_eq_zero.mp (natural_cancel (p := p) (by decide) h.big e)

end Cube
end Engel.Thin
