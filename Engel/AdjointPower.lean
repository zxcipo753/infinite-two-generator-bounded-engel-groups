module

public import Engel.SymbolPolarization
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

namespace Engel.Graded
open Engel.Graded.System

variable {B : Type} [Ring B] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]

/-- Read the derivative from the off-diagonal block of the p-th power. -/
theorem power_adjoint (x y : B) :
    powerDerivative x y p = (fun z => x*z-z*x)^[p-1] y := by
  cases subsingleton_or_nontrivial B with
  | inl h => exact h.elim _ _
  | inr h =>
    let L : Module.End (ZMod p) (B × B) :=
      { toFun := fun a => (x*a.1+y*a.2,x*a.2)
        map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,mul_add,Prod.mk_add_mk]; congr 1; abel
        map_smul' := by intros; simp [smul_add] }
    let R : Module.End (ZMod p) (B × B) :=
      { toFun := fun a => (a.1*x,a.2*x)
        map_add' := by intros; simp [add_mul]
        map_smul' := by intros; simp }
    have comm : Commute L R := by
      apply LinearMap.ext
      rintro ⟨a,b⟩
      change (x*(a*x)+y*(b*x),x*(b*x)) = ((x*a+y*b)*x,x*b*x)
      simp only [add_mul,mul_assoc]
    have lp (n : ℕ) (a b : B) :
        (L^n) (a,b) = (x^n*a+powerDerivative x y n*b,x^n*b) := by
      induction n generalizing a b with
      | zero => simp [powerDerivative]
      | succ n ih =>
        rw [pow_succ,Module.End.mul_apply]
        change (L^n) (x*a+y*b,x*b) = _
        rw [ih,powerDerivative,pow_succ]
        congr 1 <;> noncomm_ring
    have rp (n : ℕ) : (R^n) (0,1) = (0,x^n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,ih,pow_succ]
        exact Prod.ext (zero_mul _) rfl
    have lr (n : ℕ) : ((L-R)^(n+1)) (0,1) = ((fun z => x*z-z*x)^[n] y,0) := by
      induction n with
      | zero =>
        rw [pow_one]
        change (x*0+y*1,x*1) - (0*x,1*x) = (y,0)
        simp
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,ih,Function.iterate_succ_apply']
        simp [L,R]
    let : CharP (Module.End (ZMod p) (B × B)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    have eq := lr (p-1)
    have hp : p.Prime := Fact.out
    rw [Nat.sub_add_cancel hp.pos,sub_pow_char_of_commute p comm,LinearMap.sub_apply,
      lp,rp] at eq
    simpa using congrArg Prod.fst eq

theorem System.exponent_engel {G A : Type} [Group G] [Ring A] [CharP A p]
    (S : System G A B) (pow : ∀ g : G, g^p = 1)
    {x y : B} (hx : x ∈ AddSubgroup.closure S.atoms) (hy : y ∈ AddSubgroup.closure S.atoms) :
    (fun z => x*z-z*x)^[p-1] y = 0 := by
  rw [← power_adjoint p]
  exact exponent_derivative pow hx hy

end Engel.Graded
