module

public import Engel.ThinDescent

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

def left (p : ℕ) [Fact p.Prime] [LieAlgebra (ZMod p) L] (x : L) :
    Module.End (ZMod p) L where
  toFun y := ⁅x,y⁆
  map_add' _ _ := lie_add _ _ _
  map_smul' _ _ := lie_smul _ _ _

theorem left_pow (x y : L) (n : ℕ) : (left p x ^ n) y = (fun v => ⁅x,v⁆)^[n] y :=
  Module.End.pow_apply _ _ _

theorem descend (big : 5 < p) (x : L) (ne : x ≠ 0) (small : d < p)
    (nil : ∀ b, (left p x ^ d) b = 0) :
    ∃ z : L, z ≠ 0 ∧ ∀ b, (left p z ^ 3) b = 0 := by
  induction d generalizing x with
  | zero => exact (ne (nil x)).elim
  | succ d ih =>
    by_cases h : d < 3
    · refine ⟨x,ne,fun b => ?_⟩
      rw [show 3 = d+1+(2-d) by omega,pow_add,Module.End.mul_apply,nil]
    by_cases t : ∀ b, (left p x ^ d) b = 0
    · exact ih x ne (by omega) t
    obtain ⟨a,ha⟩ := not_forall.mp t
    have hD : Top (left p x) d := ⟨leibniz_lie x,nil,small,by omega⟩
    exact ih _ ha (by omega) (fun v => (left_pow _ _ _).trans (hD.descent big a v))

theorem cube (big : 5 < p) [Nontrivial L]
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0) :
    ∃ z : L, z ≠ 0 ∧ ∀ b, (left p z ^ 3) b = 0 := by
  obtain ⟨x,ne⟩ := exists_ne (0 : L)
  exact descend (d := p-1) big x ne (by omega) (fun b => (left_pow _ _ _).trans (nil x b))

end Engel.Thin
