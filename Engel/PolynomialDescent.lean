module

public import Engel.TangentCurves
public import Engel.SandwichBound

@[expose] public section

namespace Engel.Quadratic
open Thin
variable {𝕜 L : Type} [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
  {p : ℕ} [Fact p.Prime] [LieAlgebra (ZMod p) L]

theorem flexible_cube (big : 5 < p) (d : ℕ) (small : d < p) {S : Set L}
    (family : Flexible 𝕜 S) (nz : ∃ x ∈ S, x ≠ (0:L))
    (nil : ∀ x ∈ S, ∀ v, (left p x ^ d) v = 0) :
    ∃ T : Set L, Flexible 𝕜 T ∧ (∃ x ∈ T, x ≠ (0:L)) ∧ ∀ x ∈ T, Cube (left p x) := by
  induction d generalizing S with
  | zero =>
    obtain ⟨x,m,e⟩ := nz
    exact (e (nil x m x)).elim
  | succ d ih =>
    by_cases low : d < 3
    · refine ⟨S,family,nz,fun x hx => ⟨leibniz_lie x,?_,by omega⟩⟩
      intro a
      change (left p x ^ 3) a = 0
      rw [show 3 = d+1+(2-d) by omega,pow_add,Module.End.mul_apply,nil x hx]
    by_cases t : ∀ x ∈ S, ∀ v, (left p x ^ d) v = 0
    · exact ih (by omega) family nz t
    push Not at t
    obtain ⟨x,m,a,e⟩ := t
    let op (z y : L) := (fun v => ⁅z,v⁆)^[d] y
    have next := family.transform op (fun u v => u.iterate v d)
    apply ih (by omega) next
    · exact ⟨_,⟨x,m,a,rfl⟩,by simpa only [left_pow] using e⟩
    rintro _ ⟨z,k,y,rfl⟩ b
    have top : Top (left p z) d := ⟨leibniz_lie z,nil z k,small,by omega⟩
    unfold op
    rw [left_pow,← left_pow (p := p) z]
    exact top.descent big y b

/-- The Jordan power in the image of the squared adjoint, written in L. -/
def imagePower (n : ℕ) (x y : L) := (fun v => ⁅⁅x,y⁆,v⁆)^[n] ⁅x,⁅x,y⁆⁆

theorem image_power_eq {x : L} (c : Cube (left p x)) (y : L) (n : ℕ) :
    (c.algebra.power ⟨⁅x,⁅x,y⁆⁆,y,rfl⟩ n).val = imagePower n x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Jordan.power]
    change (c.act ⟨⁅x,⁅x,y⁆⁆,y,rfl⟩ _).val = _
    rw [c.act_eq (x := y) rfl,ih,imagePower,imagePower,Function.iterate_succ_apply']
    rfl

theorem image_sandwich {x : L} (c : Cube (left p x)) {n} (small : n+1 < p)
    (last : ∀ y, imagePower (n+1) x y = 0) (y) : Sandwich (imagePower n x y) := by
  have big : 2 < p := by have := c.big; omega
  let a : level (left p x) 2 := ⟨⁅x,⁅x,y⁆⁆,y,rfl⟩
  have vanish (u : level (left p x) 2) : c.algebra.power u (n+1) = 0 := by
    obtain ⟨v,ev⟩ := u.property
    have e : u = ⟨⁅x,⁅x,v⁆⁆,v,rfl⟩ := Subtype.ext ev.symm
    rw [e]
    exact Subtype.ext ((image_power_eq c v (n+1)).trans (last v))
  have z := c.algebra.last_U big small vanish a
  apply sandwich_of_square big
  intro v
  let u := c.algebra.power a n
  have t := c.U_eq u ⟨⁅x,⁅x,v⁆⁆,v,rfl⟩
  change c.algebra.U u = 0 at z
  rw [z,LinearMap.zero_apply] at t
  have e : imagePower n x y = left p x (left p x (Cube.pre u)) :=
    (image_power_eq c _ n).symm.trans (Cube.pre_eq u).symm
  rw [e,c.bridge]
  exact t.symm

end Engel.Quadratic
