module

public import Engel.SolvableEngel

@[expose] public section

namespace Engel
open Subgroup
variable {H G : Type} [Group H] [Group G] {k p : ℕ}

/-- One class bound for all quotients of H of derived length at most d.
The quotient by the d-th derived subgroup need not be finite. -/
theorem solvable_images [Group.FG H] (law : Law k H) (d : ℕ) :
    ∃ c : ℕ, ∀ (G : Type) [Group G], ∀ f : H →* G, Function.Surjective f →
      derivedSeries G d = ⊥ → (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  let D := derivedSeries H d
  let q := QuotientGroup.mk' D
  have onto := QuotientGroup.mk'_surjective D
  have sol : Group.IsSolvable (H ⧸ D) := by
    refine ⟨d,?_⟩
    rw [← map_derivedSeries_eq onto,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']
  obtain ⟨c,hc⟩ := nilpotent_iff_lowerCentralSeries.mp
    (solvable_nilpotent (push_law q onto law) sol)
  refine ⟨c,?_⟩
  intro G gr f sur hg
  have le : D ≤ f.ker := D.map_eq_bot_iff.mp ((map_derivedSeries_eq sur d).trans hg)
  apply class_push (QuotientGroup.lift D f le) _ hc
  intro y
  obtain ⟨x,rfl⟩ := sur y
  exact ⟨q x,rfl⟩

theorem derived_below (G : Type) [Group G] (n : ℕ) :
    derivedSeries G n ≤ (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact commutator_mono ih le_top

def UniformPrimeDerived (k : ℕ) : Prop :=
  ∀ (I : Type) [Finite I], ∃ d : ℕ, ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
    IsPGroup p G → Law k G → ∀ q : FreeGroup I →* G, Function.Surjective q →
      derivedSeries G d = ⊥

theorem wilson_iff_derived (k : ℕ) : WilsonFG k ↔ UniformPrimeDerived k := by
  rw [wilson_iff_uniform]
  constructor
  · intro all I fin
    obtain ⟨c,hc⟩ := all I
    refine ⟨c,?_⟩
    intro p hp G gr fg pg law f sur
    exact eq_bot_iff.mpr ((derived_below G c).trans (hc p hp G pg law f sur).le)
  intro all I fin
  obtain ⟨d,hd⟩ := all I
  have : Group.FG (RelFree I k) :=
    Group.fg_of_surjective (PresentedGroup.mk_surjective (lawRelations I k))
  obtain ⟨c,hc⟩ := solvable_images (relatively_free_law I k) d
  refine ⟨c,?_⟩
  intro p hp G gr fg pg law f sur
  obtain ⟨q,hq⟩ := universal_factor law f sur
  exact hc G q hq (hd p hp G pg law f sur)

def TwoGeneratorDerived (k p : ℕ) : Prop :=
  ∃ d : ℕ, ∀ (G : Type) [Group G] [Finite G], (∀ x : G, x^p = 1) → Law k G →
    ∀ q : Words →* G, Function.Surjective q → derivedSeries G d = ⊥

theorem class_iff_derived (k p : ℕ) : TwoGeneratorClass k p ↔ TwoGeneratorDerived k p := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c,?_⟩
    intro G gr fg power law f sur
    exact eq_bot_iff.mpr ((derived_below G c).trans (hc G power law f sur).le)
  rintro ⟨d,hd⟩
  obtain ⟨c,hc⟩ := solvable_images (law_B k p) d
  refine ⟨c,?_⟩
  intro G gr fg power law f sur
  obtain ⟨q,hq⟩ := descend f power law
  refine hc G q ?_ (hd G power law f sur)
  intro x
  obtain ⟨w,rfl⟩ := sur x
  exact ⟨_,hq w⟩

theorem residual_derived_iff (hp : 0 < p) :
    (residual (B k p)).FiniteIndex ↔ TwoGeneratorDerived k p :=
  (residual_class_iff hp).trans (class_iff_derived k p)

theorem MarkedSequence.section_of_derived {d : Scales} {b : ℕ} (s : MarkedSequence d p b)
    (hp : p.Prime) (hk : d.index ≤ k) (bound : TwoGeneratorDerived k p) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p :=
  s.section_of_class hp hk ((class_iff_derived k p).mpr bound)

end Engel
