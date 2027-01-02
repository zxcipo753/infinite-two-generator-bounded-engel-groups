module

public import Engel.Section
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

/-! The two initial words. Number the blocks from zero, so the four
absolute exponents in block j are 4j+1 through 4j+4. -/
namespace Engel
open Subgroup

def block (u v : Words) (j : ℕ) : Words :=
  u * v^(4*j+1) * u⁻¹ * (v^(4*j+2))⁻¹ * u * (v^(4*j+3))⁻¹ * u⁻¹ * v^(4*j+4)

def initial (i : Bool) : ℕ → Words
  | 0 => FreeGroup.of i
  | j+1 => initial i j * block (FreeGroup.of i) (FreeGroup.of (!i)) j

theorem block_abelian {A : Type*} [CommGroup A] (q : Words →* A)
    (u v : Words) (j : ℕ) : q (block u v j) = 1 := by
  simp only [block, map_mul, map_inv, map_pow]
  rw [show 4*j+2 = 4*j+1+1 by omega, show 4*j+4 = 4*j+3+1 by omega,
    pow_succ (q v) (4*j+1), pow_succ (q v) (4*j+3)]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one]
  abel

theorem exponent_sums {A : Type*} [CommGroup A] (q : Words →* A)
    (i : Bool) (b : ℕ) : q (initial i b) = q (FreeGroup.of i) := by
  induction b with
  | zero => rfl
  | succ j ih => rw [initial,map_mul,block_abelian,mul_one,ih]

theorem initial_primitive (i : Bool) (b : ℕ) (w : Words) (m : ℕ)
    (eq : initial i b = w^m) : m = 1 := by
  let q : Words →* Multiplicative ℤ := FreeGroup.lift (fun _ => .ofAdd 1)
  have h := exponent_sums q i b
  rw [eq,map_pow] at h
  have hv : q (FreeGroup.of i) = Multiplicative.ofAdd 1 := by unfold q; rw [FreeGroup.lift_apply_of]
  rw [hv] at h
  have hv' := congrArg Multiplicative.toAdd h
  simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul] at hv'
  have hd : (m : ℤ) ∣ 1 := ⟨_, hv'.symm⟩
  have h' : m ∣ 1 := by exact_mod_cast hd
  exact Nat.eq_one_of_dvd_one h'

variable {G H : Type} [Group G] [Group H] {p k : ℕ}

theorem marked_generators (q : Words →* G) (hq : Function.Surjective q) :
    closure (Set.range (q ∘ FreeGroup.of)) = ⊤ := by
  rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hq]

theorem initial_perfect (q : Words →* G) (hq : Function.Surjective q)
    {b : ℕ} (rel : ∀ i, q (initial i b) = 1) : Group.IsPerfect G := by
  apply Group.isPerfect_def.mpr
  apply eq_top_iff.mpr
  rw [← marked_generators q hq,closure_le]
  rintro _ ⟨i,rfl⟩
  have eq := exponent_sums (Abelianization.of.comp q) i b
  rw [MonoidHom.comp_apply,rel,map_one] at eq
  exact (QuotientGroup.eq_one_iff (N := commutator G) _).mp eq.symm

theorem perfect_infinite [Nontrivial G] [Group.IsPerfect G] (hp : p.Prime)
    (power : ∀ x : G, x^p = 1) : Infinite G := by
  have : Fact p.Prime := ⟨hp⟩
  have h : IsPGroup p G := fun x => ⟨1,by simpa using power x⟩
  exact ⟨fun _ => Group.IsPerfect.not_isNilpotent G h.isNilpotent⟩

theorem perfect_index [Group.IsPerfect G] (hp : p.Prime) (power : ∀ x : G, x^p = 1)
    (F : Subgroup G) [F.Normal] [F.FiniteIndex] : F = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  apply (QuotientGroup.eq_one_iff _).mp
  by_contra hn
  have : Nontrivial (G ⧸ F) := ⟨⟨_,_,hn⟩⟩
  exact (perfect_infinite hp (push_power _ (QuotientGroup.mk'_surjective F) power)).not_finite
    inferInstance

theorem residual_index [Group.FG G] (hp : p.Prime) (powG : ∀ x : G, x^p = 1)
    (lawG : Law k G) (wilson : WilsonFG k) : (residual G).FiniteIndex := by
  have hq := QuotientGroup.mk'_surjective (residual G)
  have : Group.ResiduallyFinite (G ⧸ residual G) := residual_quotient G
  have : Group.IsNilpotent (G ⧸ residual G) := wilson _ (push_law _ hq lawG)
  exact finiteIndex_iff_finite_quotient.mpr
    (nil_finite _ hp.pos inferInstance (push_power _ hq powG))

theorem residual_onto [Group.IsPerfect H] [(residual G).FiniteIndex] (hp : p.Prime)
    (powH : ∀ x : H, x^p = 1) (q : G →* H) (hq : Function.Surjective q) :
    Function.Surjective (q.comp (residual G).subtype) := by
  have : ((residual G).map q).Normal := Subgroup.Normal.map inferInstance q hq
  have : ((residual G).map q).FiniteIndex := FiniteIndex.map_of_surjective (residual G) hq
  rw [← MonoidHom.range_eq_top, MonoidHom.range_comp, range_subtype]
  exact perfect_index hp powH _

/-- The map is defined on the whole presented group. Both named marks are retained. -/
theorem whole_simple [Nontrivial H] [Group.IsPerfect H] (hp : p.Prime)
    (f : B k p →* H) (hf : Function.Surjective f) :
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = p := by
  have : Group.FG H := Group.fg_of_surjective hf
  obtain ⟨N,hN,hs⟩ := simple_quotient H
  let q := (QuotientGroup.mk' N).comp f
  have hq : Function.Surjective q := (QuotientGroup.mk'_surjective _).comp hf
  have pw := push_power q hq power_B
  refine ⟨_,inferInstance,q,hq,?_,perfect_infinite hp pw,hs,
    Group.IsPerfect.not_isMulCommutative _,inferInstance,push_law _ hq (law_B k p),
    exact_exponent hp pw⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, generators, Subgroup.map_top,
    MonoidHom.range_eq_top.mpr hq]

end Engel
