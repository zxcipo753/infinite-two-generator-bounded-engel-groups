module

public import Engel.EngelBaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Engel.LieResidual

@[expose] public section

namespace Engel
namespace Local
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]

theorem pair_depth (big : 5 < p)
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0) (a : Bool → L) :
    ∃ n, ∀ s ∈ line a n, s = 0 := by
  let 𝕜 := RatFunc (ZMod p)
  have : Infinite 𝕜 := Infinite.of_injective _ (RatFunc.algebraMap_injective (ZMod p))
  let j := embed (L := L) (p := p) 𝕜
  obtain ⟨n,h⟩ := infinite_depth (𝕜 := 𝕜) big (base_change 𝕜 nil) (j ∘ a)
  rw [image_line] at h
  refine ⟨n,fun s hs => ?_⟩
  exact (Module.FaithfullyFlat.one_tmul_eq_zero_iff (ZMod p) L (A := 𝕜) s).mp
    (h _ (Set.mem_image_of_mem j hs))

attribute [local instance 100] LieRing.ofAssociativeRing

theorem ring_line {A : Type} [Ring A] (a : Bool → A) (n) :
    line a n = Graded.row a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [line,Graded.row,ih]; rfl

theorem prime_lie (big : 5 < p) : Graded.PrimeLie p := by
  intro A ring alg K engel a mem
  let b : Bool → K := fun i => ⟨a i,mem i⟩
  have knil (x y : K) : (fun v => ⁅x,v⁆)^[p-1] y = 0 :=
    Subtype.ext ((map_iterate K.incl x y _).trans (engel _ x.property _ y.property))
  obtain ⟨n,h⟩ := pair_depth big knil b
  refine ⟨n,?_⟩
  rw [← ring_line]
  change ∀ s ∈ line (K.incl ∘ b) n, s = 0
  rw [image_line]
  rintro _ ⟨x,m,rfl⟩
  rw [h x m,map_zero]

end Local

namespace Bounds
open Subgroup
variable {p k : ℕ}

/-- The order control uses only the exponent relation and the two marks. -/
theorem prime_residual_index {G : Type} [Group G] (hp : p.Prime) (size : 5 < p)
    {a : Bool → G} (gen : closure (Set.range a) = ⊤) (power : ∀ x : G, x^p = 1) :
    (residual G).FiniteIndex := by
  have : Fact p.Prime := ⟨hp⟩
  exact Graded.finite_residual gen power (Local.prime_lie size)

theorem index_at (k : ℕ) (hp : p.Prime) (big : P F < p) :
    (residual (B k p)).FiniteIndex := by
  have lower (r) : c r ≤ P r := by unfold P; exact Nat.le_add_left _ _
  have size : 5 < p := lt_of_le_of_lt ((show 5 ≤ 10^2 by decide).trans
    ((tiny F radius.1 2 (by decide)).trans (lower F))) big
  exact prime_residual_index hp size (generators k p) power_B

theorem finite_orders (k : ℕ) (hp : p.Prime) (big : P F < p) : FiniteOrders k p :=
  residual_iff_orders.mp (index_at k hp big)

theorem vanishing_layer (k : ℕ) (hp : p.Prime) (big : P F < p) :
    ∃ j, LayerZero (B k p) j :=
  (residual_index_iff_layer hp.pos).mp (index_at k hp big)

/-- Corollary 11.2. The same map q witnesses both surjections. -/
theorem section_result (hp : p.Prime) (big : P F < p) (hk : n F ≤ k) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  have index := index_at k hp big
  obtain ⟨_,_,_,S,gr,q,onto,marks,inf,simple,na,perfect,law,exp⟩ := all_indices hp big hk
  exact ⟨index,S,gr,q,onto,residual_onto hp (push_power q onto power_B) q onto,
    marks,inf,simple,na,law,exp⟩

theorem residual_properties (k : ℕ) (hp : p.Prime) (big : P F < p) :
    Group.FG (residual (B k p)) ∧
    ∀ U : Subgroup (residual (B k p)), U.FiniteIndex → U = ⊤ := by
  have := index_at k hp big
  exact ⟨inferInstance,fun U _ => residual_rigid _ U⟩

end Bounds
end Engel
