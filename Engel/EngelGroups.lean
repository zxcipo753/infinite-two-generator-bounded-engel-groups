module

public import Engel.GlobalConeBound
public import Engel.InitialTree
public import Engel.PairStages
public import Engel.CoverKernel

@[expose] public section

namespace Engel.Bounds
open Cone Subgroup

theorem first_start : Nonempty (Start F (blocks F)) := Cayley.start small_upstairs

theorem active_fillings : ActiveFillings :=
  active_of_comparisons small_upstairs pair_stages.active

theorem successor (r : NC.Size) (cls : r.c = c F) (large : P F < r.p)
    (T : PositiveStage F (blocks F) r) :
    ∃ Z, Nonempty (RegularStep T.Y Z F scales r) :=
  PositiveStage.step_exists cls T (active_fillings r cls large T)

theorem tower_exists (r : NC.Size) (cls : r.c = c F) (large : P F < r.p) :
    ∃ (S : Start F (blocks F)) (C : FillingTower F (blocks F) r scales),
      C.stage 0 = S.firstStage cls := by
  obtain ⟨S⟩ := first_start
  exact ⟨S, filling_tower small_upstairs pair_stages.active S r cls large⟩

theorem sequences (p : ℕ) (hp : p.Prime) (large : P F < p) :
    ∃ s : MarkedSequence scales p (blocks F), s.Later := by
  obtain ⟨S⟩ := first_start
  exact local_sequence S active_fillings p hp large

theorem all_indices {p k : ℕ} (hp : p.Prime) (large : P F < p) (hk : n F ≤ k) :
    Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = p := by
  obtain ⟨s,h⟩ := sequences p hp large
  exact prime_conclusion hp hk s h

theorem main_result :
    ∃ k : ℕ, 0 < k ∧ k < 2^(10^36 : ℕ) ∧
    (∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H) ∧
    ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      ∃ (G : Type) (_ : Group G) (q : B k p →* G), Function.Surjective q ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = p :=
  by
    obtain ⟨I⟩ := Cayley.initial_data
    exact from_initial I small_upstairs

theorem residual_result
    {p k : ℕ} (hp : p.Prime) (large : P F < p) (hk : scales.index ≤ k)
    (layer : ∃ j, LayerZero (B k p) j) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p :=
  by
    obtain ⟨I⟩ := Cayley.initial_data
    exact residual_from_initial I small_upstairs hp large hk layer


end Engel.Bounds
