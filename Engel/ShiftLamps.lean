module

public import Engel.Pair
public import Engel.Basic

@[expose] public section

/-! Two unrestricted wreath products. The half-line functions allow a
single commutator to recover a prescribed group element at one position. -/
namespace Engel.Lamps
open SemidirectProduct
variable {C I : Type} [Group C] [AddCommGroup I]

def permute (C I : Type) [Group C] : Equiv.Perm I →* MulAut (I → C) where
  toFun g := {
    toFun := fun f i => f (g.symm i)
    invFun := fun f i => f (g i)
    left_inv := by intro f; funext i; simp
    right_inv := by intro f; funext i; simp
    map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' := by intros; rfl

abbrev Wr (C I : Type) [Group C] := SemidirectProduct (I → C) (Equiv.Perm I) (permute C I)

def lamp {I : Type} : (I → C) →* Wr C I := inl

theorem lamp_inj {I : Type} : Function.Injective (lamp (C := C) (I := I)) :=
  inl_injective

def single {I : Type} [DecidableEq I] (i : I) : C →* Wr C I :=
  lamp.comp {
    toFun := fun c j => if j = i then c else 1
    map_one' := by ext; simp
    map_mul' := by intros; ext j; by_cases h : j = i <;> simp [h] }

theorem single_apply {I : Type} [DecidableEq I] (i : I) (c : C) :
    single i c = lamp (fun j => if j = i then c else 1) := rfl

theorem single_inj {I : Type} [DecidableEq I] (i : I) :
    Function.Injective (single (C := C) i) := by
  intro c d he
  rw [single_apply,single_apply] at he
  simpa using congrFun (lamp_inj he) i

def slide (C : Type) [Group C] (t : I) : Wr C I := inr (Equiv.addRight (-t))

theorem slide_add (t u : I) : slide C (t+u) = slide C t * slide C u := by
  unfold slide
  rw [← map_mul]
  congr 1
  ext
  simp [add_comm,add_left_comm,add_assoc]

theorem slide_zero : slide C (0 : I) = 1 := by
  have h := slide_add (C := C) (0 : I) 0
  rw [add_zero] at h
  exact (mul_left_cancel (show slide C (0 : I) * slide C 0 = slide C 0 * 1 by
    rw [← h,mul_one]))

theorem slide_inv (t : I) : (slide C t)⁻¹ = slide C (-t) := by
  rw [inv_eq_iff_mul_eq_one,← slide_add,add_neg_cancel,slide_zero]

theorem shifted (f : I → C) (t : I) :
    slide C t * lamp f * (slide C t)⁻¹ = lamp (fun i => f (i+t)) := by
  unfold slide lamp
  rw [← map_inv,← inl_aut]
  apply congrArg inl
  funext i
  change f ((Equiv.addRight (-t)).symm i) = _
  simp

def mirror (C : Type) [Group C] : Wr C ℤ :=
  inr (Equiv.neg ℤ)

theorem invert (t : ℤ) : (mirror C)⁻¹ * slide C t * mirror C = (slide C t)⁻¹ := by
  unfold mirror slide
  rw [← map_inv,← map_mul,← map_mul,← map_inv]
  congr 1
  ext
  simp
  omega

theorem repeated (m : ℕ) :
    e (slide C (1 : ℤ)) (mirror C) m = slide C ((-2 : ℤ)^m) := by
  induction m with
  | zero => rw [e,pow_zero]
  | succ m ih =>
    rw [e,ih,mul_assoc,mul_assoc,← mul_assoc (mirror C)⁻¹,invert,slide_inv,← slide_add]
    congr 1
    ring

def cut (c : C) : Wr C ℤ := lamp (fun i => if i ≤ 0 then 1 else c)

theorem jump (c : C) :
    slide C (1 : ℤ) * cut c * (slide C (1 : ℤ))⁻¹ * (cut c)⁻¹ = single (0 : ℤ) c := by
  rw [cut,shifted,← map_inv,← map_mul,single_apply]
  apply congrArg lamp
  funext i
  simp only [Pi.mul_apply,Pi.inv_apply]
  split_ifs <;> first | omega | simp

end Engel.Lamps
