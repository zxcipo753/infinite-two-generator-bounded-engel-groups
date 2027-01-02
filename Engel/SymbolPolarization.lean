module

public import Engel.SymbolForms
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace Engel.Graded.System
variable {G A B : Type} [Group G] [Ring A] [Ring B] {S : System G A B}

theorem Form.differentiate {i F f} (q : S.Form i F f) :
    ∃ D, S.Derives i F f D := by
  induction q with
  | scalar _ r =>
    refine ⟨fun _ _ => 0,fun _ _ _ => by simp,fun _ => by simp,?_⟩
    intro h d a y u
    exact ⟨_,Form.zero _,fun g => by simp⟩
  | var => exact ⟨_,Derives.var _⟩
  | zero =>
    refine ⟨fun _ _ => 0,fun _ _ _ => by simp,fun _ => by simp,?_⟩
    intro h d a y u
    exact ⟨_,Form.zero _,fun g => by simp⟩
  | add _ _ p q =>
    obtain ⟨D,u⟩ := p
    obtain ⟨E,v⟩ := q
    refine ⟨fun x y => D x y + E x y,fun x y z => ?_,fun x => ?_,?_⟩
    · rw [u.add,v.add]; abel
    · rw [u.euler,v.euler,smul_add]
    intro h d a y k
    obtain ⟨F,t,r⟩ := u.step k
    obtain ⟨H,s,w⟩ := v.step k
    refine ⟨_,t.add s,fun g => ?_⟩
    rw [r,w,mul_add]
    abel
  | mul p q a b =>
    obtain ⟨_,u⟩ := a
    obtain ⟨_,v⟩ := b
    exact ⟨_,u.mul v p q⟩
  | lower _ p =>
    obtain ⟨_,u⟩ := p
    refine ⟨fun _ _ => 0,fun _ _ _ => by simp,fun _ => by simp,?_⟩
    intro h d a y k
    obtain ⟨F,t,r⟩ := u.step k
    exact ⟨_,t.lower,r⟩
  | @parameter _ _ _ m n hd _ p =>
    obtain ⟨_,u⟩ := p
    refine ⟨fun _ _ => 0,fun _ _ _ => by simp,fun _ => by simp,?_⟩
    intro h d a y k
    obtain ⟨F,t,r⟩ := u.step k
    refine ⟨_,t.parameter (n-1) hd,fun g => ?_⟩
    rw [r,mul_add,← mul_assoc,← mul_assoc (S.t^d),← pow_add,← pow_add,Nat.add_comm m d]

theorem Derives.zero {i F f D} (u : S.Derives i F f D)
    (zero : ∀ g, F g = 0)
    (prev : ∀ {H h}, S.Form (i-1) H h → (∀ g, H g = 0) →
      ∀ x ∈ AddSubgroup.closure S.atoms, h x = 0)
    {x : B} (hx : x ∈ AddSubgroup.closure S.atoms) :
    ∀ y ∈ AddSubgroup.closure S.atoms, D x y = 0 := by
  let m : B →+ B := AddMonoidHom.mk' (D x) (u.add x)
  suffices AddSubgroup.closure S.atoms ≤ m.ker from fun _ hy => this hy
  rw [AddSubgroup.closure_le]
  rintro y ⟨g,d,a,k⟩
  obtain ⟨H,t,r⟩ := u.step k
  change D x y = 0
  refine prev t ?_ x hx
  intro v
  apply S.cancel d
  have e := r v
  rw [zero,zero,zero_add] at e
  exact e.symm.trans (mul_zero _).symm

theorem vanish {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) B] (n : ℕ) (small : n < p)
    {F f} (q : S.Form n F f) (zero : ∀ g, F g = 0) :
    ∀ x ∈ AddSubgroup.closure S.atoms, f x = 0 := by
  induction n generalizing F f with
  | zero =>
    intro x _
    obtain ⟨a,r,_,_,h⟩ := q.constant_term x
    rw [zero] at r
    exact (h rfl).trans (S.unique r)
  | succ n ih =>
    intro x hx
    obtain ⟨D,u⟩ := q.differentiate
    have e := u.zero zero (by
      intro H h t z
      rw [Nat.cast_succ,add_sub_cancel_right] at t
      exact ih (by omega) t z) hx x hx
    rw [u.euler,natCast_zsmul] at e
    have ne : ((n+1:ℕ) : ZMod p) ≠ 0 := fun h => by
      have t := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt small,ZMod.val_zero] at t
      omega
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)] at e
    have d := congrArg (fun a : B => ((n+1:ℕ) : ZMod p)⁻¹ • a) e
    simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul,smul_zero] using d

def powerDerivative (x y : B) : ℕ → B
  | 0 => 0
  | n+1 => powerDerivative x y n * x + x^n * y

theorem power_forms (S : System G A B) (n : ℕ) :
    S.Form n (fun g => S.diff g ^ n) (fun x => x^n) ∧
    S.Derives n (fun g => S.diff g ^ n) (fun x => x^n)
      (fun x y => powerDerivative x y n) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,pow_zero,powerDerivative]
    refine ⟨Form.scalar (Commute.one_right _) S.one,fun _ _ _ => by simp,fun _ => by simp,?_⟩
    intro h d a y u
    exact ⟨_,Form.zero _,fun g => by simp⟩
  | succ n ih =>
    simp only [Nat.cast_succ,pow_succ,powerDerivative]
    exact ⟨ih.1.mul Form.var,ih.2.mul (Derives.var S) ih.1 Form.var⟩

theorem exponent_derivative {p : ℕ} [Fact p.Prime] [CharP A p] [Algebra (ZMod p) B]
    (power : ∀ g : G, g^p = 1) {x y : B} (hx : x ∈ AddSubgroup.closure S.atoms)
    (hy : y ∈ AddSubgroup.closure S.atoms) : powerDerivative x y p = 0 := by
  apply (S.power_forms p).2.zero _ _ hx y hy
  · intro g
    rw [diff,sub_pow_char_of_commute p (Commute.one_right _),← map_pow,power,map_one,one_pow,sub_self]
  intro H h t z
  have hp : p.Prime := Fact.out
  rw [← Nat.cast_one (R := ℤ),← Nat.cast_sub hp.pos] at t
  exact vanish (p := p) (p-1) (by have := hp.pos; omega) t z

end Engel.Graded.System
