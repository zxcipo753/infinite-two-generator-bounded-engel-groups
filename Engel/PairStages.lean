module

public import Engel.PairSurvey
public import Engel.OverlapReduction

@[expose] public section

namespace Engel

theorem PositiveStage.pair_geometry {u b : ℕ} {r : NC.Size} (T : PositiveStage u b r)
    (cls : r.c = Bounds.c u) : T.Y.PairGeometry u := by
  have ret := Stage.pair_data T.retained
  exact (Stage.pair_inclusion T.geom ret cls T.square).geometry T.geom ret cls

namespace Bounds
open Cone Subgroup

theorem overlap_stages : OverlapStages :=
  fun _ cls _ T => Stage.pair_inclusion T.geom (Stage.pair_data T.retained) cls T.square

theorem pair_stages : PairStages := overlap_stages.pairs

theorem ordinary_successor (up : SmallUpstairs) (r : NC.Size) (cls : r.c = c F)
    (hp : P F < r.p) (T : PositiveStage F (blocks F) r) :
    ∃ Z, Nonempty (RegularStep T.Y Z F scales r) :=
  step_of_overlap up r cls hp T (overlap_stages r cls hp T)

theorem from_initial (I : InitialData) (up : SmallUpstairs) :
    ∃ k : ℕ, 0 < k ∧ k < 2^(10^36 : ℕ) ∧
    (∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H) ∧
    ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      ∃ (G : Type) (_ : Group G) (q : B k p →* G), Function.Surjective q ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = p :=
  from_geometry I up pair_stages

theorem residual_from_initial (I : InitialData) (up : SmallUpstairs)
    {p k : ℕ} (hp : p.Prime) (large : P F < p) (hk : scales.index ≤ k)
    (layer : ∃ j, LayerZero (B k p) j) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p :=
  residual_from_geometry I up pair_stages hp large hk layer

end Bounds
end Engel
