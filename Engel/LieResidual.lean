module

public import Engel.TranslationSpaces
public import Engel.FiniteOrders
public import Engel.CountableKernels

@[expose] public section

namespace Engel
open Subgroup
namespace Graded
open Action
variable {p : ℕ} [Fact p.Prime] {G H : Type} [Group G] [Group H]

theorem quotient_bound {n} (fixed : space (translate p G) (n+1) ≤ space (translate p G) n)
    [Finite (space (translate p G) n)] [Finite H]
    (pow : ∀ g : G, g^p = 1) (q : G →* H) (onto : Function.Surjective q) :
    Nat.card H ≤ Nat.card (space (translate p G) n) := by
  classical
  have stable : space (translate p H) (n+1) ≤ space (translate p H) n :=
    fun f hf => (pullback q onto f n).mp (fixed ((pullback q onto f (n+1)).mpr hf))
  let d (x y : H) : ZMod p := if x = y then 1 else 0
  let j (x : H) : space (translate p G) n :=
    ⟨d x ∘ q,(pullback q onto _ n).mpr
      (exhaustion _ (push_power _ onto pow) stable (d x))⟩
  apply Nat.card_le_card_of_injective j
  intro x y e
  obtain ⟨a,rfl⟩ := onto y
  have t : d x (q a) = d (q a) (q a) := congrFun (congrArg Subtype.val e) a
  by_contra ne
  simp [d,ne] at t

/-- No Engel assumption on the group, nor uniformity in the Lie input. -/
theorem finite_residual {a : Bool → G} (gen : closure (Set.range a) = ⊤)
    (pow : ∀ g : G, g^p = 1) (lie : PrimeLie p) : (residual G).FiniteIndex := by
  obtain ⟨m,hm⟩ := stabilization (translate p G) pow lie gen
  have := finite_space p gen m
  refine maximal_finite_quotient _ ⟨Nat.card (space (translate p G) m),?_⟩
  intro K normal index
  have : Finite (G ⧸ K) := finiteIndex_iff_finite_quotient.mp index
  rw [index_eq_card]
  exact quotient_bound hm pow (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)

end Graded
namespace Bounds
variable {p k : ℕ}

theorem residual_of_lie (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (lie : Graded.PrimeLie p) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  have : Fact p.Prime := ⟨hp⟩
  exact residual_result hp big (comparison.1.le.trans hk)
    ((residual_index_iff_layer hp.pos).mp (Graded.finite_residual (generators k p) power_B lie))

end Bounds
end Engel
