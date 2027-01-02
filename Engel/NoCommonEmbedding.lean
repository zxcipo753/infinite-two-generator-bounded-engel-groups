module

public import Engel.CrossedActions

@[expose] public section

namespace Engel.Crossed
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] {p : ℕ}

def e₁ (p : ℕ) : Plane p := .ofAdd (1,0)
def e₂ (p : ℕ) : Plane p := .ofAdd (0,1)

theorem first_action (p : ℕ) : ⁅letter p,mark p false (e₁ p)⁆ = mark p false (e₂ p) := by
  rw [commutatorElement_def,e₁,conjugate,← map_inv,← map_mul]
  apply congrArg
  apply Multiplicative.toAdd.injective
  simp [e₂]

theorem second_action (p : ℕ) : ⁅letter p,mark p true (e₂ p)⁆ = mark p true (e₁ p) := by
  rw [commutatorElement_def,e₂,conjugate,← map_inv,← map_mul]
  apply congrArg
  apply Multiplicative.toAdd.injective
  simp [e₁]

theorem finite_shear (p : ℕ) [NeZero p] : Finite (Shear p) :=
  Finite.of_injective (fun a : Shear p => (a.x,a.y,a.t)) (by
    intro a b eq
    simp only [Prod.mk.injEq] at eq
    exact Shear.ext eq.1 eq.2.1 eq.2.2)

theorem class_exact [Fact p.Prime] :
    (⊤ : Subgroup (Shear p)).lowerCentralSeries 2 = ⊥ ∧
    (⊤ : Subgroup (Shear p)).lowerCentralSeries 1 ≠ ⊥ := by
  refine ⟨shear_class p,fun h => ?_⟩
  have u : ⁅letter p,mark p false (e₁ p)⁆ ∈
      (⊤ : Subgroup (Shear p)).lowerCentralSeries 1 :=
    commutator_mem_commutator (mem_top _) (mem_top _)
  rw [h,mem_bot,first_action,← map_one (mark p false)] at u
  have k := marked_injective p false u
  exact one_ne_zero (show (1:ZMod p) = 0 from congrArg (fun x : Plane p => x.toAdd.2) k)

theorem exponent_exact [Fact p.Prime] (odd : Odd p) : Monoid.exponent (Shear p) = p := by
  have : Nontrivial (Shear p) := ⟨letter p,1,fun h =>
    one_ne_zero (show (1:ZMod p) = 0 from congrArg Shear.t h)⟩
  exact exact_exponent Fact.out (shear_exponent odd)

/-- In a nilpotent target the two commutator relations force both
basis vectors into every term of the lower central series. -/
theorem crossed_trivial [Group.IsNilpotent G] (x y a b : G)
    (hx : ⁅a,x⁆ = y) (hy : ⁅b,y⁆ = x) : x = 1 ∧ y = 1 := by
  have all (n : ℕ) : x ∈ (⊤ : Subgroup G).lowerCentralSeries n ∧
      y ∈ (⊤ : Subgroup G).lowerCentralSeries n := by
    induction n with
    | zero => exact ⟨mem_top _,mem_top _⟩
    | succ n ih =>
      rw [lowerCentralSeries_succ,commutator_comm]
      exact ⟨hy ▸ commutator_mem_commutator (mem_top _) ih.2,
        hx ▸ commutator_mem_commutator (mem_top _) ih.1⟩
  obtain ⟨n,h⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent G)
  simpa only [h,mem_bot] using all n

theorem no_common_embedding [Fact p.Prime] [Finite G] (pg : IsPGroup p G)
    (f g : Shear p →* G) (hf : Function.Injective f)
    (agree : ∀ x, f (mark p false x) = g (mark p true x)) : False := by
  have : Group.IsNilpotent G := pg.isNilpotent
  have a : ⁅f (letter p),f (mark p false (e₁ p))⁆ = f (mark p false (e₂ p)) := by
    simpa only [commutatorElement_def,map_mul,map_inv] using congrArg f (first_action p)
  have b : ⁅g (letter p),f (mark p false (e₂ p))⁆ = f (mark p false (e₁ p)) := by
    rw [agree,agree]
    simpa only [commutatorElement_def,map_mul,map_inv] using congrArg g (second_action p)
  have e := (crossed_trivial _ _ _ _ a b).1
  rw [← map_one f] at e
  have k := marked_injective p false ((hf e).trans (map_one _).symm)
  exact one_ne_zero (show (1:ZMod p) = 0 from congrArg (fun x : Plane p => x.toAdd.1) k)

end Engel.Crossed
