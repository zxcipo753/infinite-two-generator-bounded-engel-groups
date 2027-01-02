module

public import Engel.TowerMarks
public import Engel.WilsonLayers
public import Engel.TreeOverlap

@[expose] public section

namespace Engel
open Bounds Subgroup Cone

theorem Stage.axial_only {Y : Stage} {u : ℕ}
    (none : ¬ (Y.pairsAt u).Nonempty) : Y.PairGeometry u := by
  exact ⟨fun E h => (none ⟨E,h⟩).elim,fun E h => (none ⟨E,h.1⟩).elim⟩

namespace Bounds

/-- The common initial data are all on the source side of the
exceptional filling. No quotient or marked sequence is specified. -/
structure InitialData where
  Y : Stage
  geo : Geometry Y
  q : Words →* Y.G
  onto : Function.Surjective q
  nontrivial : Nontrivial Y.G
  short : ∀ j, Y.disp (q (FreeGroup.of j)) Y.base ≤ 2*10^31
  free : ∀ a : Y.G, IsOfFinOrder a → a = 1
  gap : ∀ a t, Y.Stable a t → 0 < t → 10^31 < t
  C : Family Y (invEps F) (10^35)
  small : C.Small
  rel : ∀ j, ∃ W, q (initial j (blocks F)) ∈ C.N W
  full : ∀ W, C.E W = C.N W

theorem InitialData.start (I : InitialData) (up : SmallUpstairs) :
    Nonempty (Start F (blocks F)) :=
  Family.initial_quotient I.geo (up _ _ I.C I.geo I.small) I.q I.onto I.nontrivial
    I.short I.free I.gap I.rel I.full

def PairStages : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p → ∀ T : PositiveStage F (blocks F) r,
    (T.Y.pairsAt F).Nonempty → T.Y.PairGeometry F

theorem PairStages.active (pair : PairStages) : ActiveComparisons := by
  intro r cls hp T _
  by_cases h : (T.Y.pairsAt F).Nonempty
  · exact pair r cls hp T h
  exact Stage.axial_only h

theorem axial_successor (up : SmallUpstairs) {r : NC.Size} (cls : r.c = c F) (hp : P F < r.p)
    (T : PositiveStage F (blocks F) r) (none : ¬ (T.Y.pairsAt F).Nonempty) :
    ∃ Z, Nonempty (RegularStep T.Y Z F scales r) := by
  obtain ⟨C,h,o⟩ := T.selected_family cls hp rounded_scale (Stage.axial_only none) scales rfl rfl
  exact Family.equivariant_filling T.geom (up _ _ C T.geom h) o

theorem from_geometry (I : InitialData) (up : SmallUpstairs) (pair : PairStages) :
    ∃ k : ℕ, 0 < k ∧ k < 2^(10^36 : ℕ) ∧
    (∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H) ∧
    ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      ∃ (G : Type) (_ : Group G) (q : B k p →* G), Function.Surjective q ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = p := by
  obtain ⟨S⟩ := I.start up
  obtain ⟨k,h,l,tf,all⟩ := local_family S (active_of_comparisons up pair.active)
  refine ⟨k,h,l,tf,fun p hp big => ?_⟩
  obtain ⟨inf,ex,c,⟨G,g,q,m,_,rest⟩,_⟩ := all p hp big
  exact ⟨inf,ex,c,G,g,q,m,rest⟩

theorem residual_from_geometry (I : InitialData) (up : SmallUpstairs) (pair : PairStages)
    {p k : ℕ} (hp : p.Prime) (large : P F < p) (hk : scales.index ≤ k)
    (layer : ∃ j, LayerZero (B k p) j) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  obtain ⟨S⟩ := I.start up
  obtain ⟨s,_⟩ := sequence_of_comparisons up pair.active S p hp large
  exact s.section_of_class hp hk ((residual_class_iff hp.pos).mp
    ((residual_index_iff_layer hp.pos).mpr layer))

end Bounds
end Engel
