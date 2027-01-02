module

public import Engel.JordanRecurrence

@[expose] public section

namespace Engel.Quadratic
variable {p : ℕ} [Fact p.Prime] {J : Type} [AddCommGroup J] [Module (ZMod p) J]

namespace Jordan
variable (A : Jordan p J)

theorem tangent_succ (x : J) (n : ℕ) : A.tangent x (n+1) = A.M x * A.tangent x n + A.mult x (n+1) := rfl

theorem tangent_step (big : 2 < p) (x : J) (n : ℕ) :
    A.U x * A.tangent x n =
      A.M x * A.tangent x (n+1) + A.M x * A.tangent x (n+1) - A.tangent x (n+2) := by
  induction n with
  | zero =>
    simp only [tangent,mult,power,U]
    noncomm_ring
  | succ n ih =>
    rw [A.tangent_succ x (n+2),A.recurrence big x (n+1),A.tangent_succ x (n+1),
      A.tangent_succ x n,mul_add,← mul_assoc,(A.comm_U x).symm.eq,mul_assoc,ih]
    simp only [A.tangent_succ x (n+1),A.tangent_succ x n]
    noncomm_ring

theorem nil_U (big : 2 < p) (x : J) {m : ℕ} (small : m < p)
    (nil : ∀ a, A.power a m = 0) : A.U x ^ m = 0 := by
  have h (i j : ℕ) (t : A.U x^i * A.tangent x j = 0)
      (u : A.U x^i * A.tangent x (j+1) = 0) : A.U x^(i+j) = 0 := by
    induction j generalizing i with
    | zero => simpa [tangent] using t
    | succ j ih =>
      rw [show i+(j+1) = (i+1)+j by omega]
      apply ih (i+1)
      · rw [pow_succ,mul_assoc,A.tangent_step big,mul_sub,mul_add,
          ← mul_assoc,((A.comm_U x).symm.pow_left i).eq,mul_assoc,t,u,mul_zero,add_zero,sub_zero]
      rw [pow_succ',mul_assoc,t,mul_zero]
  have t := A.derivative small nil x
  simpa using h 0 m (by rw [t,mul_zero]) (by
    rw [A.tangent_succ x m,t,mult,nil,map_zero,mul_zero,add_zero,mul_zero])

theorem mult_product (big : 2 < p) (x : J) (n k : ℕ) :
    A.mult x n * A.mult x (n+k) + A.mult x n * A.mult x (n+k) =
      A.mult x (n+n+k) + A.U x^n * A.mult x k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero => simp [mult]
  | one =>
    rw [show 1+1+k = k+2 by omega,Nat.add_comm 1 k,A.recurrence big x k,
      pow_one,sub_add_cancel]
    rfl
  | more n ih j =>
    rw [A.recurrence big x n,
      show n+2+(n+2)+k = n+n+(k+2)+2 by omega,A.recurrence big x (n+n+(k+2))]
    let X := A.M x
    let U := A.U x
    let V := A.mult x (n+2+k)
    have e := j (k+1)
    have f := ih (k+2)
    rw [show n+1+(k+1) = n+2+k by omega,
      show n+1+(n+1)+(k+1) = n+n+(k+2)+1 by omega] at e
    rw [show n+(k+2) = n+2+k by omega] at f
    calc
      _ = X * (A.mult x (n+1)*V + A.mult x (n+1)*V) +
          X * (A.mult x (n+1)*V + A.mult x (n+1)*V) -
          U * (A.mult x n*V + A.mult x n*V) := by unfold X U V; noncomm_ring
      _ = _ := by
        unfold X U V
        rw [e,f,A.recurrence big x k,mul_add,mul_add,
          ← mul_assoc (A.M x) (A.U x ^ (n+1)),((A.comm_U x).pow_right (n+1)).eq,
          ← mul_assoc (A.U x) (A.U x^n),← pow_succ',pow_succ (A.U x) (n+1)]
        noncomm_ring

end Jordan
end Engel.Quadratic
