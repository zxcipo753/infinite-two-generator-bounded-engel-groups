module

public import Engel.Aligned
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Engel.Crossed
open Subgroup
open scoped commutatorElement
variable {p : ℕ}

/-- Coordinates for the split extension. The last factor acts on the
first two coordinates by (x,y) ↦ (x,y+tx). Swapping the basis in
the kernel gives the other extension of the same marked group. -/
@[ext]
structure Shear (p : ℕ) where
  x : ZMod p
  y : ZMod p
  t : ZMod p

instance shearGroup (p : ℕ) : Group (Shear p) where
  one := ⟨0,0,0⟩
  mul a b := ⟨a.x+b.x,a.y+b.y+a.t*b.x,a.t+b.t⟩
  inv a := ⟨-a.x,-a.y+a.t*a.x,-a.t⟩
  mul_assoc := by
    intro a b c
    apply Shear.ext
    · exact add_assoc _ _ _
    · change a.y+b.y+a.t*b.x+c.y+(a.t+b.t)*c.x =
        a.y+(b.y+c.y+b.t*c.x)+a.t*(b.x+c.x)
      ring
    exact add_assoc _ _ _
  one_mul := by
    intro a
    apply Shear.ext
    · exact zero_add _
    · change 0+a.y+0*a.x = a.y
      simp
    exact zero_add _
  mul_one := by
    intro a
    apply Shear.ext
    · exact add_zero _
    · change a.y+0+a.t*0 = a.y
      simp
    exact add_zero _
  inv_mul_cancel := by
    intro a
    apply Shear.ext
    · exact neg_add_cancel _
    · change -a.y+a.t*a.x+a.y+ -a.t*a.x = 0
      ring
    exact neg_add_cancel _

theorem coordinates (a b : Shear p) :
    (a*b).x = a.x+b.x ∧ (a*b).y = a.y+b.y+a.t*b.x ∧ (a*b).t = a.t+b.t :=
  ⟨rfl,rfl,rfl⟩

abbrev Plane (p : ℕ) := Multiplicative (ZMod p × ZMod p)

def mark (p : ℕ) (swap : Bool) : Plane p →* Shear p where
  toFun v := if swap then ⟨v.toAdd.2,v.toAdd.1,0⟩ else ⟨v.toAdd.1,v.toAdd.2,0⟩
  map_one' := by cases swap <;> rfl
  map_mul' := by
    intro a b
    cases swap <;> apply Shear.ext <;> simp [coordinates]

def last (p : ℕ) : Multiplicative (ZMod p) →* Shear p where
  toFun t := ⟨0,0,t.toAdd⟩
  map_one' := rfl
  map_mul' := by intros; apply Shear.ext <;> simp [coordinates]

theorem marked_injective (p : ℕ) (s : Bool) : Function.Injective (mark p s) := by
  intro a b e
  have x := congrArg Shear.x e
  have y := congrArg Shear.y e
  apply Multiplicative.toAdd.injective
  cases s
  · exact Prod.ext x y
  exact Prod.ext y x

theorem split (s : Bool) (a : Shear p) :
    ∃! z : Plane p × Multiplicative (ZMod p), mark p s z.1 * last p z.2 = a := by
  let v : Plane p := .ofAdd (if s then (a.y,a.x) else (a.x,a.y))
  have e : mark p s v * last p (.ofAdd a.t) = a := by
    cases s <;> apply Shear.ext <;> simp [coordinates,v,mark,last]
  refine ⟨(v,.ofAdd a.t),e,?_⟩
  rintro ⟨u,t⟩ eq
  change mark p s u * last p t = a at eq
  have ht : t = Multiplicative.ofAdd a.t := by
    apply Multiplicative.toAdd.injective
    have h := congrArg Shear.t eq
    cases s <;> simpa [coordinates,mark,last] using h
  subst t
  exact Prod.ext (marked_injective p s (mul_right_cancel (eq.trans e.symm))) rfl

def letter (p : ℕ) : Shear p := last p (.ofAdd 1)

theorem conjugate (p : ℕ) (s : Bool) (x y : ZMod p) :
    letter p * mark p s (.ofAdd (x,y)) * (letter p)⁻¹ =
    mark p s (.ofAdd (if s then (x+y,y) else (x,y+x))) := by
  rw [mul_inv_eq_iff_eq_mul]
  cases s <;> apply Shear.ext <;> simp [coordinates,mark,letter,last]

theorem central (a b : Shear p) : ⁅a,b⁆ ∈ center (Shear p) := by
  have x : (⁅a,b⁆ : Shear p).x = 0 := by
    change a.x + b.x + -a.x + -b.x = 0
    ring
  have t : (⁅a,b⁆ : Shear p).t = 0 := by
    change a.t + b.t + -a.t + -b.t = 0
    ring
  rw [mem_center_iff]
  intro c
  apply Shear.ext <;> simp [coordinates,x,t,add_comm]

theorem shear_class (p : ℕ) : (⊤ : Subgroup (Shear p)).lowerCentralSeries 2 = ⊥ := by
  have h : (⊤ : Subgroup (Shear p)).lowerCentralSeries 1 ≤ center (Shear p) :=
    commutator_le.mpr (fun a _ b _ => central a b)
  rw [lowerCentralSeries_succ]
  apply commutator_eq_bot_iff_le_centralizer.mpr
  exact fun a ha b _ => mem_center_iff.mp (h ha) b

theorem powers (a : Shear p) (n : ℕ) :
    (a^n).x = n*a.x ∧ (a^n).t = n*a.t ∧
    2*(a^n).y = 2*n*a.y+n*((n:ZMod p)-1)*a.t*a.x := by
  induction n with
  | zero =>
    rw [pow_zero]
    change (0:ZMod p) = _ ∧ (0:ZMod p) = _ ∧ 2*(0:ZMod p) = _
    simp
  | succ n ih =>
    obtain ⟨x,t,y⟩ := ih
    rw [pow_succ,(coordinates _ _).1,(coordinates _ _).2.1,(coordinates _ _).2.2,x,t,
      Nat.cast_succ]
    exact ⟨by ring,by ring,by linear_combination y⟩

theorem shear_exponent [Fact p.Prime] (odd : Odd p) (a : Shear p) : a^p = 1 := by
  have hn : (2:ZMod p) ≠ 0 := by
    have ne : ¬p ∣ 2 := by
      have pp := (Fact.out : p.Prime).two_le
      intro d
      have := Nat.le_of_dvd (by decide : 0 < 2) d
      obtain ⟨i,hi⟩ := odd
      omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp ne
  obtain ⟨x,t,y⟩ := powers a p
  simp only [ZMod.natCast_self,zero_mul,mul_zero,zero_add] at x y t
  exact Shear.ext x ((mul_eq_zero.mp y).resolve_left hn) t

end Engel.Crossed
