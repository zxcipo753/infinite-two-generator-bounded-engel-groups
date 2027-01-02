module

public import Engel.JordanPowers

@[expose] public section

namespace Engel.Quadratic
variable {p : ℕ} [Fact p.Prime] {J : Type} [AddCommGroup J] [Module (ZMod p) J]

namespace Jordan
variable (A : Jordan p J)

theorem linearize (big : 2 < p) (x y : J) :
    A.M y * A.M (A.M x x) - A.M (A.M x x) * A.M y =
      (A.M (A.M x y) * A.M x - A.M x * A.M (A.M x y)) +
      (A.M (A.M x y) * A.M x - A.M x * A.M (A.M x y)) := by
  have e := (A.identity (x+y)).eq
  have f := (A.identity (x-y)).eq
  have g := (A.identity y).eq
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,A.symm y x] at e f
  apply sub_eq_zero.mp
  apply Thin.natural_cancel (p := p) (n := 2) (by decide) big
  rw [two_nsmul]
  have t := sub_eq_zero.mpr e
  have u := sub_eq_zero.mpr f
  have v := sub_eq_zero.mpr g
  refine Eq.trans ?_ ((congrArg₂ (·-·) (congrArg₂ (·-·) t u) (congrArg₂ (·+·) v v)).trans (by simp))
  noncomm_ring

theorem square (x : J) (n : ℕ) : A.M (A.M x x) (A.power x n) = A.power x (n+2) := by
  induction n with
  | zero => exact A.symm _ _
  | succ n ih =>
    rw [power,← Module.End.mul_apply,(A.identity x).symm.eq,Module.End.mul_apply,ih]
    rfl

theorem recurrence_aux (big : 2 < p) (x : J) (n : ℕ)
    (c : Commute (A.M x) (A.mult x n)) :
    A.mult x (n+2) = (A.mult x (n+1) * A.M x + A.mult x (n+1) * A.M x) -
      A.U x * A.mult x n := by
  cases n with
  | zero =>
    simp only [mult,power,U,mul_one]
    abel
  | succ n =>
    apply LinearMap.ext
    intro y
    have e := DFunLike.congr_fun (A.linearize big x y) (A.power x n)
    simp only [LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply,A.square,
      A.symm y (A.power x n),A.symm y (A.power x (n+2)),A.symm (A.M x y) (A.power x n)] at e
    rw [show A.M x (A.power x n) = A.power x (n+1) from rfl,
      A.symm (A.M x y) (A.power x (n+1))] at e
    simp only [mult,U,LinearMap.sub_apply,LinearMap.add_apply,Module.End.mul_apply]
    have t : A.M (A.power x n) (A.M x y) = A.M x (A.M (A.power x n) y) :=
      DFunLike.congr_fun c.symm.eq y
    rw [sub_eq_iff_eq_add.mp e,t]
    abel

theorem comm_U (x : J) : Commute (A.M x) (A.U x) := by
  exact (((Commute.refl _).mul_right (Commute.refl _)).add_right
    ((Commute.refl _).mul_right (Commute.refl _))).sub_right (A.identity x)

theorem comm_mult (big : 2 < p) (x : J) (n : ℕ) : Commute (A.M x) (A.mult x n) ∧
    Commute (A.U x) (A.mult x n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨Commute.one_right _,Commute.one_right _⟩
  | one => exact ⟨Commute.refl _,(A.comm_U x).symm⟩
  | more n ih j =>
    rw [A.recurrence_aux big x n ih.1]
    have r := j.1.mul_right (Commute.refl _)
    have t := j.2.mul_right (A.comm_U x).symm
    exact ⟨(r.add_right r).sub_right ((A.comm_U x).mul_right ih.1),
      (t.add_right t).sub_right ((Commute.refl _).mul_right ih.2)⟩

theorem recurrence (big : 2 < p) (x : J) (n : ℕ) :
    A.mult x (n+2) = (A.M x * A.mult x (n+1) + A.M x * A.mult x (n+1)) -
      A.U x * A.mult x n := by
  rw [A.recurrence_aux big x n (A.comm_mult big x n).1,(A.comm_mult big x (n+1)).1.eq]

end Jordan
end Engel.Quadratic
