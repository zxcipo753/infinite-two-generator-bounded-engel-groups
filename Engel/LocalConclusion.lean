module

public import Engel.LocalIteration
public import Engel.ResidualClass
public import Engel.Examples

@[expose] public section
namespace Engel.Bounds
open Subgroup

/-- Only nonempty fillings at positive stages need a local existence proof. -/
def ActiveFillings : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p →
    ∀ T : PositiveStage F (blocks F) r, T.Y.Active scales →
      ∃ Z, Nonempty (RegularStep T.Y Z F scales r)

theorem sequence_at (u b : ℕ) (lo : 2^(10^35 : ℕ) < u)
    (hi : u < 2^(3*(5*10^34) : ℕ)) (S : Start u b)
    (fill : ∀ r : NC.Size, r.c = c u → P u < r.p →
      ∀ T : PositiveStage u b r, T.Y.Active (make u lo hi) →
        ∃ Z, Nonempty (RegularStep T.Y Z u (make u lo hi) r))
    (p : ℕ) (hp : p.Prime) (h : P u < p) :
    ∃ s : MarkedSequence (make u lo hi) p b, s.Later := by
  let r : NC.Size := ⟨c u,p,(show 2 ≤ 12 by decide).trans (large u lo),hp,
    (Nat.le_add_left _ _).trans_lt h⟩
  exact (local_iteration (make u lo hi) u b r rfl rfl rfl lo hi rfl rfl S (fill r rfl h)).1

theorem local_sequence (S : Start F (blocks F)) (fill : ActiveFillings)
    (p : ℕ) (hp : p.Prime) (h : P F < p) :
    ∃ s : MarkedSequence scales p (blocks F), s.Later :=
  sequence_at F (blocks F) radius.1 radius.2 S fill p hp h

/-- The same first quotient is used for every prime. The residual
conclusion needs only the two-generator bound at the particular prime. -/
theorem local_family (S : Start F (blocks F)) (fill : ActiveFillings) :
    ∃ k : ℕ, 0 < k ∧ k < 2^(10^36 : ℕ) ∧
    (∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H) ∧
    ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      (∃ (G : Type) (_ : Group G) (q : B k p →* G), Function.Surjective q ∧
        (TwoGeneratorClass k p → Function.Surjective (q.comp (residual (B k p)).subtype)) ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = p) ∧
      ((residual (B k p)).FiniteIndex ↔ TwoGeneratorClass k p) := by
  refine ⟨n F,positive F,comparison.2.1,torsion_free le_rfl ?_,?_⟩
  · intro p hp h
    obtain ⟨s,_⟩ := local_sequence S fill p hp h
    exact ⟨s⟩
  intro p hp h
  obtain ⟨s,l⟩ := local_sequence S fill p hp (comparison.2.2.trans h)
  obtain ⟨inf,ex,cl,G,gr,q,sur,gen,i,sim,na,perf,law,pow⟩ := prime_conclusion hp le_rfl s l
  refine ⟨inf,ex,cl,⟨G,gr,q,sur,?_,gen,i,sim,na,perf,law,pow⟩,residual_class_iff hp.pos⟩
  intro hc
  have := (residual_class_iff hp.pos).mpr hc
  exact residual_onto hp (push_power q sur power_B) q sur

end Engel.Bounds
