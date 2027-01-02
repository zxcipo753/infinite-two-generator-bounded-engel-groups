module

public import Engel.PrimeCoordinates
public import Engel.FiniteEngel
public import Engel.Retraction

@[expose] public section

namespace Engel
open Subgroup
variable {H G : Type} [Group H] [Group G] {c k : ℕ}

/-- A single class bound is required for fixed k and fixed finite
generator type I, uniformly over all primes and orders. -/
def UniformPrimeClass (k : ℕ) : Prop :=
  ∀ (I : Type) [Finite I], ∃ c : ℕ, ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → Law k G → ∀ q : FreeGroup I →* G, Function.Surjective q →
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥

theorem class_push (f : H →* G) (onto : Function.Surjective f)
    (h : (⊤ : Subgroup H).lowerCentralSeries c = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  have e := congrArg (Subgroup.map f) h
  rwa [map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr onto,Subgroup.map_bot] at e

theorem finite_factor_residual [Finite G] (f : H →* G) (onto : Function.Surjective f) :
    ∃ q : (H ⧸ residual H) →* G, Function.Surjective q := by
  have le : residual H ≤ f.ker := fun x hx => hx _ inferInstance (finiteIndex_ker f)
  refine ⟨QuotientGroup.lift _ f le,fun g => ?_⟩
  obtain ⟨x,rfl⟩ := onto g
  exact ⟨QuotientGroup.mk x,rfl⟩

theorem universal_factor {I : Type} (law : Law k G) (f : FreeGroup I →* G)
    (onto : Function.Surjective f) : ∃ q : RelFree I k →* G, Function.Surjective q := by
  have h : normalClosure (lawRelations I k) ≤ f.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨a,b,rfl⟩
    change f (e a b k) = 1
    rw [map_e,law]
  refine ⟨QuotientGroup.lift _ f h,fun g => ?_⟩
  obtain ⟨x,rfl⟩ := onto g
  exact ⟨PresentedGroup.mk _ x,rfl⟩

theorem wilson_uniform (w : WilsonFG k) : UniformPrimeClass k := by
  intro I fin
  let H := RelFree I k
  have : Group.FG H := Group.fg_of_surjective (PresentedGroup.mk_surjective (lawRelations I k))
  have : Group.ResiduallyFinite (H ⧸ residual H) := residual_quotient H
  obtain ⟨c,hc⟩ := nilpotent_iff_lowerCentralSeries.mp
    (w _ (push_law _ (QuotientGroup.mk'_surjective (residual H)) (relatively_free_law I k)))
  refine ⟨c,?_⟩
  intro p hp G gr fg pg law f onto
  obtain ⟨q,hq⟩ := universal_factor law f onto
  obtain ⟨j,hj⟩ := finite_factor_residual q hq
  exact class_push j hj hc

/-- Pass from prime-power images to arbitrary finite images, without
changing the generator count or the bound on the class. -/
theorem finite_class_of_prime_class [Finite G] (law : Law k G)
    (bound : ∀ (p : ℕ), p.Prime → ∀ (H : Type) [Group H] [Finite H],
      IsPGroup p H → ∀ q : G →* H, Function.Surjective q →
        (⊤ : Subgroup H).lowerCentralSeries c = ⊥) :
    (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae.out 1 5 rfl rfl).mp (finite_nilpotent law)
  apply eq_bot_iff.mpr
  intro x hx
  apply mem_bot.mpr
  apply e.symm.injective
  rw [map_one]
  funext p P
  let q : G →* (P : Subgroup G) :=
    { toFun := fun y => e.symm y p P
      map_one' := by simp
      map_mul' := by intros; simp }
  have onto : Function.Surjective q := by
    intro y
    obtain ⟨u,hu⟩ := Function.surjective_eval
      (β := fun Q : Sylow p G => ↥(Q : Subgroup G)) P y
    obtain ⟨v,hv⟩ := Function.surjective_eval
      (β := fun r : (Nat.card G).primeFactors => ∀ Q : Sylow r G, ↥(Q : Subgroup G)) p u
    refine ⟨e v,?_⟩
    change e.symm (e v) p P = y
    rw [e.symm_apply_apply,show v p = u from hv]
    exact hu
  exact class_map q (bound p (Nat.prime_of_mem_primeFactors p.property) _ P.isPGroup' q onto) hx

theorem class_detected [Group.ResiduallyFinite H]
    (bound : ∀ (G : Type) [Group G] [Finite G], ∀ q : H →* G, Function.Surjective q →
      (⊤ : Subgroup G).lowerCentralSeries c = ⊥) :
    (⊤ : Subgroup H).lowerCentralSeries c = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  apply mem_bot.mpr
  apply Group.eq_one_of_forall_finiteIndexNormalSubgroup x
  intro N
  let q := QuotientGroup.mk' N.toSubgroup
  exact (QuotientGroup.eq_one_iff _).mp
    (class_map q (bound _ q (QuotientGroup.mk'_surjective _)) hx)

theorem uniform_wilson (unif : UniformPrimeClass k) : WilsonFG k := by
  intro H gr fg rf law
  obtain ⟨I,fin,f,onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  obtain ⟨c,hc⟩ := unif I
  apply nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨c,class_detected ?_⟩
  intro G inst finite q hq
  apply finite_class_of_prime_class (push_law q hq law)
  intro p hp T gp ft pt a ha
  exact hc p hp T pt (push_law (a.comp q) (ha.comp hq) law)
    ((a.comp q).comp f) ((ha.comp hq).comp onto)

theorem wilson_iff_uniform (k : ℕ) : WilsonFG k ↔ UniformPrimeClass k :=
  ⟨wilson_uniform,uniform_wilson⟩

end Engel
