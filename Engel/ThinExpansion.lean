module

public import Engel.ThinRise

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

namespace Top
variable (h : Top D d)
include h

theorem pair (a b : L) (hb : D (D b) = 0) (n : ℕ) :
    (D^(n+1)) ⁅a,b⁆ = ⁅(D^(n+1)) a,b⁆ + (n+1) • ⁅(D^n) a,D b⁆ := by
  induction n with
  | zero => simp [h.deriv]
  | succ n ih =>
    rw [pow_succ' D (n+1),Module.End.mul_apply,ih,map_add,map_nsmul,h.deriv,h.deriv,
      hb,lie_zero,add_zero,Module.End.mul_apply,← Module.End.mul_apply D (D^n),
      ← pow_succ',succ_nsmul _ (n+1)]
    abel

theorem triple (a b : L) (hb : D (D (D b)) = 0) (n : ℕ) :
    (2:ℕ) • ((D^(n+1)) ⁅a,b⁆) = (2:ℕ) • ⁅(D^(n+1)) a,b⁆ +
      (n+1) • ((2:ℕ) • ⁅(D^n) a,D b⁆ + n • ⁅(D^(n-1)) a,D (D b)⁆) := by
  induction n generalizing a with
  | zero => simp [h.deriv,smul_add]
  | succ n ih =>
    rw [pow_succ D (n+1),Module.End.mul_apply,h.deriv,map_add,smul_add,ih,h.pair a (D b) hb n,
      Module.End.mul_apply,← Module.End.mul_apply (D^n) D,← pow_succ]
    have e : n • ⁅(D^(n-1)) (D a),D (D b)⁆ = n • ⁅(D^n) a,D (D b)⁆ := by
      cases n with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one,pow_succ,Module.End.mul_apply]
    rw [e,Nat.succ_sub_one]
    simp only [smul_add,succ_nsmul]
    abel

theorem relation (m : ℕ) (eq : d = m+2) (a b : L) :
    (2:ℕ) • ⁅D ((D^(m+1)) a),(D^(m+1)) b⁆ +
      d • ⁅(D^(m+1)) a,D ((D^(m+1)) b)⁆ = 0 := by
  have db : D ((D^m) b) = (D^(m+1)) b := by rw [pow_succ',Module.End.mul_apply]
  have e (v : L) : (D^d) v = D ((D^(m+1)) v) := by rw [eq,pow_succ',Module.End.mul_apply]
  have t := h.triple a ((D^m) b) (by rw [db,← e]; exact h.last ⟨b,rfl⟩) d
  rw [h.nil,h.nil,zero_lie,smul_zero,zero_add,db,e,
    show d-1 = m+1 by omega] at t
  exact natural_cancel (by omega) h.small t.symm

end Top
end Engel.Thin
