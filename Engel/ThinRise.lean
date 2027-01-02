module

public import Engel.PrimeLie
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

def level (D : Module.End (ZMod p) L) (n : ℕ) := LinearMap.range (D^n)

structure Top (D : Module.End (ZMod p) L) (d : ℕ) : Prop where
  deriv : ∀ a b, D ⁅a,b⁆ = ⁅D a,b⁆ + ⁅a,D b⁆
  nil : ∀ a, (D^(d+1)) a = 0
  small : d+1 < p
  large : 3 ≤ d

theorem natural_cancel {M : Type} [AddCommGroup M] [Module (ZMod p) M]
    {n : ℕ} (h : 0 < n) (s : n < p) {x : M} (e : n • x = 0) : x = 0 := by
  have ne : (n : ZMod p) ≠ 0 := fun t => by
    have y := congrArg ZMod.val t
    rw [ZMod.val_natCast_of_lt s,ZMod.val_zero] at y
    omega
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)] at e
  have t := congrArg (fun a : M => (n : ZMod p)⁻¹ • a) e
  simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul,smul_zero] using t

namespace Top
variable (h : Top D d)
include h

theorem last {z} (hz : z ∈ level D d) : D z = 0 := by
  obtain ⟨a,rfl⟩ := hz
  simpa only [pow_succ',Module.End.mul_apply] using h.nil a

theorem move {z} (hz : z ∈ level D d) (n : ℕ) (b : L) :
    ⁅z,(D^n) b⁆ = (D^n) ⁅z,b⁆ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,← ih,h.deriv,
      h.last hz,zero_lie,zero_add]

/-- Modulo the second image, only the first two terms of the
derivation expansion are needed. This works also when d+1 = p-1. -/
theorem linear (a b : L) (n : ℕ) (hb : (D^(n+1)) b = 0) :
    (level D 2).mkQ ⁅(D^(n+1)) a,b⁆ =
      (n+1) • (level D 2).mkQ (D ⁅(D^n) a,b⁆) := by
  let q := (level D 2).mkQ
  induction n generalizing b with
  | zero =>
    rw [pow_one] at hb
    simp only [Nat.zero_add,pow_one,pow_zero,Module.End.one_apply,h.deriv,hb,lie_zero,add_zero,one_smul]
  | succ n ih =>
    rw [pow_succ,Module.End.mul_apply] at hb
    have e : q (D ⁅(D^n) a,D b⁆) = -q (D ⁅(D^(n+1)) a,b⁆) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← map_add,← map_add,add_comm,pow_succ',Module.End.mul_apply,← h.deriv]
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    have t := congrArg q (h.deriv ((D^(n+1)) a) b)
    rw [map_add,ih _ hb,e,smul_neg,← Module.End.mul_apply,← pow_succ' D (n+1)] at t
    rw [succ_nsmul]
    exact (eq_add_neg_iff_add_eq.mp t).symm.trans (add_comm _ _)

theorem first {z} (hz : z ∈ level D d) (b : L) : ⁅z,D b⁆ ∈ level D 2 := by
  obtain ⟨a,rfl⟩ := hz
  have t := h.linear a b d (h.nil b)
  rw [h.nil,zero_lie,map_zero,h.deriv,h.last (show (D^d) a ∈ level D d from ⟨a,rfl⟩),
    zero_lie,zero_add] at t
  exact (Submodule.Quotient.mk_eq_zero _).mp (natural_cancel (by omega) h.small t.symm)

theorem rise {z} (hz : z ∈ level D d) {n : ℕ} (pos : 0 < n)
    {b} (hb : b ∈ level D n) : ⁅z,b⁆ ∈ level D (n+1) := by
  obtain ⟨v,rfl⟩ := hb
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨w,e⟩ := h.first hz v
  rw [pow_succ,Module.End.mul_apply,h.move hz,← e]
  exact ⟨w,by rw [← Module.End.mul_apply,← pow_add]⟩

theorem abelian {z w} (hz : z ∈ level D d) (hw : w ∈ level D d) : ⁅z,w⁆ = 0 := by
  obtain ⟨b,e⟩ := h.rise hz (by have := h.large; omega) hw
  exact e.symm.trans (h.nil b)

end Top
end Engel.Thin
