module

public import Engel.CubicJordan

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

namespace Cube
variable (h : Cube D)

include h

theorem bridge (a v : L) : ⁅D (D a),⁅D (D a),v⁆⁆ =
    ⁅D a,⁅D a,D (D v)⁆⁆ + ⁅D a,⁅D a,D (D v)⁆⁆ - ⁅D ⁅a,D a⁆,D (D v)⁆ := by
  have t := h.abelian a (show D (D ⁅a,v⁆) ∈ level D 2 from ⟨_,rfl⟩)
  have r : ⁅D (D a),⁅D a,D v⁆⁆ = ⁅D ⁅a,D a⁆,D (D v)⁆ - ⁅D a,⁅D a,D (D v)⁆⁆ := by
    rw [leibniz_lie,← lie_skew (D (D a)) (D a),← h.product a a,neg_lie,
      lie_skew, h.symmetry,← lie_skew (D (D a)) (D v),h.symmetry v a,lie_neg,sub_eq_add_neg]
  have s : ⁅D (D a),⁅a,D (D v)⁆⁆ = -⁅D ⁅a,D a⁆,D (D v)⁆ := by
    rw [leibniz_lie,h.abelian a (show D (D v) ∈ level D 2 from ⟨v,rfl⟩),
      lie_zero,add_zero,h.auxiliary,← lie_skew (D (D a)) a,neg_lie]
  rw [h.expand,lie_add,lie_add,lie_add,r,s] at t
  rw [eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left t)]
  abel

theorem find (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0)
    [Nontrivial (level D 2)] : ∃ z : L, z ≠ 0 ∧ ∀ v : L, ⁅z,⁅z,v⁆⁆ = 0 := by
  have e (a : level D 2) : h.algebra.power a (p-1) = 0 :=
    Subtype.ext ((h.jordan_power a (p-1)).trans (nil _ _))
  obtain ⟨a,ne,z⟩ := h.algebra.zero_divisor (by have := h.big; omega) e
  refine ⟨a.val,fun r => ne (Subtype.ext r),fun v => ?_⟩
  have t := h.U_eq a ⟨D (D v),v,rfl⟩
  rw [z,LinearMap.zero_apply] at t
  rw [← pre_eq a,h.bridge]
  exact t.symm

end Cube

def Sandwich (z : L) : Prop :=
  (∀ v : L, ⁅z,⁅z,v⁆⁆ = 0) ∧ (∀ u v : L, ⁅z,⁅u,⁅z,v⁆⁆⁆ = 0)

include p in
theorem sandwich_of_square (big : 2 < p) {z : L} (h : ∀ v : L, ⁅z,⁅z,v⁆⁆ = 0) :
    Sandwich z := by
  refine ⟨h,fun u v => ?_⟩
  have t := h ⁅u,v⁆
  rw [leibniz_lie z u,lie_add,leibniz_lie,h,zero_lie,zero_add,leibniz_lie z u,h,lie_zero,
    add_zero] at t
  rw [leibniz_lie z u,h,lie_zero,add_zero]
  exact natural_cancel (p := p) (n := 2) (by decide) big (by rw [two_nsmul]; exact t)

theorem sandwich [Nontrivial L] (big : 5 < p)
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0) : ∃ z : L, z ≠ 0 ∧ Sandwich z := by
  obtain ⟨x,ne,t⟩ := cube big nil
  let T := left p x
  have c : Cube T := ⟨leibniz_lie x,t,by omega⟩
  suffices ∃ z : L, z ≠ 0 ∧ ∀ v : L, ⁅z,⁅z,v⁆⁆ = 0 by
    obtain ⟨z,e,r⟩ := this
    exact ⟨z,e,sandwich_of_square (p := p) (by omega) r⟩
  cases subsingleton_or_nontrivial (level T 2) with
  | inr k => exact c.find nil
  | inl k =>
    exact ⟨x,ne,fun v => congrArg Subtype.val
      (k.elim (⟨T (T v),v,rfl⟩ : level T 2) 0)⟩

end Engel.Thin
