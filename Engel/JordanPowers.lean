module

public import Engel.DifferenceDegree

@[expose] public section

namespace Engel.Quadratic
variable {p : ℕ} [Fact p.Prime] {J : Type} [AddCommGroup J] [Module (ZMod p) J]

/-- A commutative multiplication with the linear Jordan identity. -/
structure Jordan (p : ℕ) [Fact p.Prime] (J : Type) [AddCommGroup J] [Module (ZMod p) J] where
  M : J →ₗ[ZMod p] Module.End (ZMod p) J
  symm : ∀ a b, M a b = M b a
  identity : ∀ a, Commute (M a) (M (M a a))

namespace Jordan
variable (A : Jordan p J)

/-- The power with exponent n+1. -/
def power (x : J) : ℕ → J
  | 0 => x
  | n+1 => A.M x (power x n)

def mult (x : J) : ℕ → Module.End (ZMod p) J
  | 0 => 1
  | n+1 => A.M (A.power x n)

def U (x : J) := A.M x * A.M x + A.M x * A.M x - A.M (A.M x x)

def tangent (x : J) : ℕ → Module.End (ZMod p) J
  | 0 => 1
  | n+1 => A.M x * tangent x n + A.mult x (n+1)

def cross (x y : J) (t : ZMod p) : ℕ → J
  | 0 => 0
  | n+1 => A.M y (A.power x n) + t^n • A.M x (A.power y n) +
      (A.M x (cross x y t n) + t • A.M y (cross x y t n))

theorem expand (x y : J) (t : ZMod p) (n : ℕ) :
    A.power (x+t • y) n = A.power x n + t^(n+1) • A.power y n + t • A.cross x y t n := by
  induction n with
  | zero => simp [power,cross]
  | succ n ih =>
    rw [power,ih,cross,power,power,map_add,map_smul]
    simp only [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add,smul_smul,pow_succ',mul_assoc,mul_comm (t^n) t]
    abel

theorem cross_degree (x y : J) (n : ℕ) : Degree n (fun t => A.cross x y t (n+1)) := by
  induction n with
  | zero =>
    simp only [cross,pow_zero,one_smul,map_zero,smul_zero,add_zero]
    exact Degree.const _ _
  | succ n ih =>
    exact ((Degree.const _ _).add (Degree.monomial _ _)).add
      (((ih.map (A.M x)).raise).add (ih.map (A.M y)).times)

theorem cross_zero (x y : J) (n : ℕ) : A.cross x y 0 (n+1) = A.tangent x (n+1) y := by
  induction n with
  | zero =>
    simp only [cross,tangent,power,mult,pow_zero,one_smul,map_zero,zero_smul,add_zero,mul_one,
      LinearMap.add_apply]
    rw [A.symm y]
  | succ n ih =>
    rw [cross,tangent,ih,LinearMap.add_apply,Module.End.mul_apply,mult,zero_pow (by omega),
      zero_smul,zero_smul,add_zero,add_zero,A.symm y,add_comm]

theorem derivative {m : ℕ} (small : m < p) (nil : ∀ x, A.power x m = 0) (x : J) :
    A.tangent x m = 0 := by
  cases m with
  | zero =>
    apply LinearMap.ext
    exact fun v => nil v
  | succ n =>
    apply LinearMap.ext
    intro y
    rw [← A.cross_zero]
    apply (A.cross_degree x y n).vanish (Finset.univ.erase 0)
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,ZMod.card]
      omega
    intro t ht
    have ne := (Finset.mem_erase.mp ht).1
    have e := A.expand x y t (n+1)
    rw [nil,nil,nil,smul_zero,add_zero,zero_add] at e
    have k := congrArg (fun a => t⁻¹ • a) e.symm
    simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul,smul_zero] using k

end Jordan
end Engel.Quadratic
