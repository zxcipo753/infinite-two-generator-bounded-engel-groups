module

public import Engel.JordanTangent

@[expose] public section

namespace Engel.Quadratic
variable {p : ℕ} [Fact p.Prime] {J : Type} [AddCommGroup J] [Module (ZMod p) J]

namespace Jordan
variable (A : Jordan p J)

theorem last_U (big : 2 < p) {n : ℕ} (small : n+1 < p)
    (last : ∀ x, A.power x (n+1) = 0) (x : J) : A.U (A.power x n) = 0 := by
  have later (j : ℕ) : A.power x (n+1+j) = 0 := by
    induction j with
    | zero => exact last x
    | succ j ih => rw [← Nat.add_assoc,power,ih,map_zero]
  have sq (j : ℕ) : A.M (A.power x n) (A.power x j) = 0 := by
    induction j with
    | zero => rw [power,A.symm]; exact last x
    | succ j ih =>
      have c : Commute (A.M x) (A.M (A.power x n)) := (A.comm_mult big x (n+1)).1
      rw [power,← Module.End.mul_apply,c.symm.eq,Module.End.mul_apply,ih,map_zero]
  have u := A.nil_U big x (m := n+1) (by omega) last
  have v := A.mult_product big x (n+1) 0
  rw [Nat.add_zero,Nat.add_zero,show n+1+(n+1) = n+1+n+1 by omega,u,zero_mul,add_zero,
    mult,mult,later,map_zero] at v
  rw [U,sq,map_zero,sub_zero]
  exact v

theorem zero_divisor [Nontrivial J] (big : 2 < p)
    (nil : ∀ x, A.power x (p-1) = 0) : ∃ a : J, a ≠ 0 ∧ A.U a = 0 := by
  classical
  have ex : ∃ n, ∀ x, A.power x n = 0 := ⟨p-1,nil⟩
  have small := Nat.find_min' ex nil
  have last := Nat.find_spec ex
  cases eq : Nat.find ex with
  | zero =>
    obtain ⟨x,ne⟩ := exists_ne (0 : J)
    exact (ne (by rw [eq] at last; exact last x)).elim
  | succ n =>
    rw [eq] at small last
    have h := Nat.find_min ex (show n < Nat.find ex by omega)
    obtain ⟨x,ne⟩ := not_forall.mp h
    refine ⟨A.power x n,ne,?_⟩
    exact A.last_U big (by omega) last x

end Jordan
end Engel.Quadratic
