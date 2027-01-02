module

public import Engel.UniformClass
public import Engel.MarkedLimit

@[expose] public section

namespace Engel
open Subgroup
variable {k p : ℕ}

/-- This bound concerns exactly the two-generator finite images with
the exponent and law of the presentation. It is not a pointwise bound
depending on the order of the image. -/
def TwoGeneratorClass (k p : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (G : Type) [Group G] [Finite G], (∀ x : G, x^p = 1) → Law k G →
    ∀ q : Words →* G, Function.Surjective q → (⊤ : Subgroup G).lowerCentralSeries c = ⊥

theorem residual_class_iff (hp : 0 < p) :
    (residual (B k p)).FiniteIndex ↔ TwoGeneratorClass k p := by
  let R := residual (B k p)
  let f := QuotientGroup.mk' R
  have onto := QuotientGroup.mk'_surjective R
  have law := push_law f onto (law_B k p)
  have power := push_power f onto (power_B (k := k) (p := p))
  constructor
  · intro h
    have : Finite (B k p ⧸ R) := finiteIndex_iff_finite_quotient.mp h
    obtain ⟨c,hc⟩ := nilpotent_iff_lowerCentralSeries.mp (finite_nilpotent law)
    refine ⟨c,?_⟩
    intro G gr fin exp l q hq
    obtain ⟨a,ha⟩ := descend q exp l
    have sur : Function.Surjective a := by
      intro x
      obtain ⟨w,rfl⟩ := hq x
      exact ⟨_,ha w⟩
    obtain ⟨j,hj⟩ := finite_factor_residual a sur
    exact class_push j hj hc
  rintro ⟨c,hc⟩
  have : Group.ResiduallyFinite (B k p ⧸ R) := residual_quotient (B k p)
  have bound : (⊤ : Subgroup (B k p ⧸ R)).lowerCentralSeries c = ⊥ := by
    apply class_detected
    intro G gr fin q hq
    exact hc G (push_power q hq power) (push_law q hq law)
      ((q.comp f).comp (PresentedGroup.mk _)) ((hq.comp onto).comp (PresentedGroup.mk_surjective _))
  have : Group.IsNilpotent (B k p ⧸ R) := nilpotent_iff_lowerCentralSeries.mpr ⟨c,bound⟩
  exact finiteIndex_iff_finite_quotient.mpr (nil_finite _ hp inferInstance power)

theorem prime_class_specialize (hp : p.Prime) (all : UniformPrimeClass k) :
    TwoGeneratorClass k p := by
  obtain ⟨c,hc⟩ := all Bool
  refine ⟨c,?_⟩
  intro G gr fin power law f hf
  exact hc p hp G (fun x => ⟨1,by simpa using power x⟩) law f hf

theorem MarkedSequence.section_of_class {d : Scales} {b : ℕ} (s : MarkedSequence d p b)
    (hp : p.Prime) (hk : d.index ≤ k) (bound : TwoGeneratorClass k p) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  have hr := (residual_class_iff hp.pos).mpr bound
  obtain ⟨S,g,q,hq,z,inf,hs,na,perf,law,ex⟩ := s.simple hp hk
  exact ⟨hr,S,g,q,hq,residual_onto hp (push_power q hq power_B) q hq,z,inf,hs,na,law,ex⟩

end Engel
