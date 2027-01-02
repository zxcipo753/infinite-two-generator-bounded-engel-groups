module

public import Engel.GeometricCovers

@[expose] public section

namespace Engel
open Subgroup
variable {k p : ℕ}

/-- A uniform bound on *orders*, with no bound on class in the premise. -/
theorem maximal_finite_quotient (G : Type) [Group G]
    (bound : ∃ b : ℕ, ∀ K : Subgroup G, K.Normal → K.FiniteIndex → K.index ≤ b) :
    (residual G).FiniteIndex := by
  let S := {n : ℕ | ∃ K : Subgroup G, K.Normal ∧ K.FiniteIndex ∧ K.index = n}
  have ne : S.Nonempty := ⟨_,⊤,inferInstance,inferInstance,rfl⟩
  obtain ⟨b,hb⟩ := bound
  have bd : BddAbove S := by
    refine ⟨b,?_⟩
    rintro n ⟨K,h,f,rfl⟩
    exact hb K h f
  obtain ⟨K,h,f,e⟩ := Nat.sSup_mem ne bd
  have eq : residual G = K := by
    refine le_antisymm (fun x hx => hx K h f) ?_
    intro x hx N n i
    have sub : K ≤ K ⊓ N := by
      by_contra bad
      have lt : K ⊓ N < K := lt_of_le_not_ge inf_le_left bad
      have l := index_strictAnti lt
      exact l.not_ge (e ▸ (le_csSup bd (show (K ⊓ N).index ∈ S from
        ⟨K ⊓ N,inferInstance,inferInstance,rfl⟩)))
    exact (sub hx).2
  rw [eq]
  exact f

/-- The precise order statement needed for the application. -/
def FiniteOrders (k p : ℕ) : Prop :=
  ∃ b : ℕ, ∀ (H : Type) [Group H] [Finite H], Law k H → (∀ x : H, x^p = 1) →
    ∀ q : Words →* H, Function.Surjective q → Nat.card H ≤ b

theorem residual_iff_orders : (residual (B k p)).FiniteIndex ↔ FiniteOrders k p := by
  constructor
  · intro h
    let R := residual (B k p)
    have : Finite (B k p ⧸ R) := finiteIndex_iff_finite_quotient.mp h
    refine ⟨Nat.card (B k p ⧸ R),?_⟩
    intro H gr fi law pow q onto
    obtain ⟨a,ha⟩ := descend q pow law
    have sur : Function.Surjective a := by
      intro y
      obtain ⟨w,rfl⟩ := onto y
      exact ⟨_,ha w⟩
    obtain ⟨j,hj⟩ := finite_factor_residual a sur
    exact Nat.card_le_card_of_surjective j hj
  rintro ⟨b,h⟩
  refine maximal_finite_quotient _ ⟨b,?_⟩
  intro K normal fin
  have : Finite (B k p ⧸ K) := finiteIndex_iff_finite_quotient.mp fin
  let q := QuotientGroup.mk' K
  have o := QuotientGroup.mk'_surjective K
  rw [index_eq_card]
  exact h _ (push_law q o (law_B k p)) (push_power q o power_B)
    (q.comp (PresentedGroup.mk _)) (o.comp (PresentedGroup.mk_surjective _))

namespace Bounds

/-- A two-generator restricted Burnside bound at the one prime is sufficient.
This implication does not invoke a bound at any other rank or prime. -/
theorem residual_of_order_bound (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (bound : ∃ b : ℕ, ∀ (H : Type) [Group H] [Finite H], (∀ x : H, x^p = 1) →
      ∀ q : Words →* H, Function.Surjective q → Nat.card H ≤ b) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  obtain ⟨b,h⟩ := bound
  apply residual_result hp big (comparison.1.le.trans hk)
  apply (residual_index_iff_layer hp.pos).mp
  exact residual_iff_orders.mpr ⟨b,fun H _ _ _ => h H⟩

end Bounds
end Engel
