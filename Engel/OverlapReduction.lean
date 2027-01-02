module

public import Engel.StrictSystole
public import Engel.CoverKernel

@[expose] public section

namespace Engel.Bounds
open Cone Subgroup

def OverlapStages : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p →
    ∀ T : PositiveStage F (blocks F) r, T.Y.OverlapInclusion F

theorem OverlapStages.pairs (h : OverlapStages) : PairStages :=
  fun r cls hp T _ => (h r cls hp T).geometry T.geom (Stage.pair_data T.retained) cls

theorem step_of_overlap (up : SmallUpstairs) (r : NC.Size) (cls : r.c = c F)
    (hp : P F < r.p) (T : PositiveStage F (blocks F) r) (h : T.Y.OverlapInclusion F) :
    ∃ Z, Nonempty (RegularStep T.Y Z F scales r) := by
  obtain ⟨C,small,o⟩ := T.selected_family cls hp rounded_scale
    (h.geometry T.geom (Stage.pair_data T.retained) cls) scales rfl rfl
  exact Family.equivariant_filling T.geom (up _ _ C T.geom small) o

theorem from_overlap (I : InitialData) (up : SmallUpstairs) (pair : OverlapStages) :
    ∃ k : ℕ, 0 < k ∧ k < 2^(10^36 : ℕ) ∧
    (∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H) ∧
    ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      ∃ (G : Type) (_ : Group G) (q : B k p →* G), Function.Surjective q ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = p :=
  from_geometry I up pair.pairs

theorem residual_from_overlap (I : InitialData) (up : SmallUpstairs) (pair : OverlapStages)
    {p k : ℕ} (hp : p.Prime) (large : P F < p) (hk : scales.index ≤ k)
    (layer : ∃ j, LayerZero (B k p) j) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p :=
  residual_from_geometry I up pair.pairs hp large hk layer

end Engel.Bounds
