module

public import Engel.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! A representation with a regular filtration parameter t. The
relation reduces an operator modulo t. It need only be defined for
operators preserving the subspace by which we take the quotient. -/
namespace Engel.Graded
open scoped commutatorElement

structure System (G A B : Type) [Group G] [Ring A] [Ring B] where
  ρ : G →* A
  t : A
  regular : Function.Injective (fun x => t * x)
  central : ∀ g, Commute t (ρ g)
  red : A → B → Prop
  zero : red 0 0
  one : red 1 1
  param : red t 0
  trivial : ∀ g, red (ρ g) 1
  add : ∀ {a b x y}, red a x → red b y → red (a+b) (x+y)
  sub : ∀ {a b x y}, red a x → red b y → red (a-b) (x-y)
  mul : ∀ {a b x y}, red a x → red b y → red (a*b) (x*y)
  unique : ∀ {x}, red 0 x → x = 0

namespace System
variable {G A B : Type} [Group G] [Ring A] [Ring B] (S : System G A B)

def diff (g : G) := S.ρ g - 1

theorem red_diff (g : G) : S.red (S.diff g) 0 := by
  simpa [diff] using S.sub (S.trivial g) S.one

theorem central_diff (g : G) : Commute S.t (S.diff g) :=
  (S.central g).sub_right (Commute.one_right _)

theorem cancel (n : ℕ) : Function.Injective (fun x => S.t^n * x) := by
  induction n with
  | zero => intro x y h; simpa using h
  | succ n ih =>
    intro x y h
    simp only [pow_succ',mul_assoc] at h
    exact ih (S.regular h)

theorem red_pow {a : A} {b : B} (h : S.red a b) (n : ℕ) : S.red (a^n) (b^n) := by
  induction n with
  | zero => simpa using S.one
  | succ n ih => rw [pow_succ,pow_succ]; exact S.mul ih h

theorem red_eq {a : A} {x y : B} (h : S.red a x) (k : S.red a y) : x = y := by
  have e := S.sub h k
  rw [sub_self] at e
  exact sub_eq_zero.mp (S.unique e)

structure Initial (g : G) (n : ℕ) (x : A) (y : B) : Prop where
  pos : 0 < n
  factor : S.diff g = S.t^n * x
  commute : Commute S.t x
  symbol : S.red x y

def atoms : Set B := {y | ∃ g n x, S.Initial g n x y}

theorem atom_power {p : ℕ} [Fact p.Prime] [CharP A p] (pow : ∀ g : G, g^p = 1)
    {y : B} (h : y ∈ S.atoms) : y^p = 0 := by
  obtain ⟨g,n,x,i⟩ := h
  have z : S.diff g ^ p = 0 := by
    rw [diff,sub_pow_char_of_commute p (Commute.one_right _),← map_pow,pow,map_one,one_pow,sub_self]
  rw [i.factor,(i.commute.pow_left n).mul_pow,← pow_mul] at z
  have e : x^p = 0 := S.cancel (n*p) (by simp only [mul_zero]; exact z)
  have t := S.red_pow i.symbol p
  rw [e] at t
  exact S.unique t

theorem exchange {n m : ℕ} {x y : A} (cx : Commute S.t x) :
    S.t^n*x * (S.t^m*y) = S.t^(n+m)*(x*y) := by
  rw [pow_add,mul_assoc,mul_assoc,← mul_assoc x,(cx.pow_left m).symm.eq,mul_assoc]

theorem bracket {a b : B} (ha : a ∈ S.atoms) (hb : b ∈ S.atoms) :
    a*b-b*a ∈ S.atoms := by
  obtain ⟨g,n,x,i⟩ := ha
  obtain ⟨h,m,y,j⟩ := hb
  let k := (h*g)⁻¹
  refine ⟨⁅g,h⁆,n+m,(x*y-y*x)*S.ρ k,Nat.add_pos_left i.pos _,?_,
    ((i.commute.mul_right j.commute).sub_right (j.commute.mul_right i.commute)).mul_right
      (S.central k),?_⟩
  · have eq : S.diff ⁅g,h⁆ = (S.diff g*S.diff h - S.diff h*S.diff g)*S.ρ k := by
      have hg : S.ρ (h*g)*S.ρ k = 1 := by rw [← map_mul]; simp [k]
      have he : ⁅g,h⁆ = g*h*k := by rw [commutatorElement_def]; unfold k; group
      rw [diff,he,map_mul,← hg,map_mul,map_mul]
      unfold diff
      noncomm_ring
    rw [eq,i.factor,j.factor,S.exchange i.commute,S.exchange j.commute,Nat.add_comm m n,
      ← mul_sub,mul_assoc]
  simpa only [mul_one] using S.mul (S.sub (S.mul i.symbol j.symbol)
    (S.mul j.symbol i.symbol)) (S.trivial k)

end System
end Engel.Graded
