module

public import Engel.LieTail
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Lie.Subalgebra

@[expose] public section

namespace Engel.Graded
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Local nilpotence in rank two, in the Lie algebras of associative
algebras over the prime field. The depth may depend on the pair. -/
def PrimeLie (p : ℕ) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra (ZMod p) B] (L : LieSubalgebra (ZMod p) B),
    (∀ x ∈ L, ∀ y ∈ L, (fun z => x*z-z*x)^[p-1] y = 0) →
    ∀ a : Bool → B, (∀ i, a i ∈ L) → ∃ n, ∀ s ∈ row a n, s = 0

namespace System
variable {G A B : Type} [Group G] [Ring A] [Ring B] (S : System G A B)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) B]

def symbols : LieSubalgebra (ZMod p) B where
  toSubmodule := AddSubgroup.toZModSubmodule p (AddSubgroup.closure S.atoms)
  lie_mem' := by
    intro x y hx hy
    change x ∈ AddSubgroup.closure S.atoms at hx
    change y ∈ AddSubgroup.closure S.atoms at hy
    change ⁅x,y⁆ ∈ AddSubgroup.closure S.atoms
    induction hx,hy using AddSubgroup.closure_induction₂ with
    | mem x y h k => exact AddSubgroup.subset_closure (S.bracket h k)
    | zero_left => simp
    | zero_right => simp
    | add_left _ _ _ _ _ _ a b => rw [add_lie]; exact add_mem a b
    | add_right _ _ _ _ _ _ a b => rw [lie_add]; exact add_mem a b
    | neg_left _ _ _ _ h => rw [neg_lie]; exact neg_mem h
    | neg_right _ _ _ _ h => rw [lie_neg]; exact neg_mem h

theorem stop [CharP A p] (power : ∀ g : G, g^p = 1) (lie : PrimeLie p)
    (a : Bool → B) (h : ∀ i, a i ∈ S.atoms) : ∃ n, Stops a n 1 := by
  have nil := lie B (S.symbols p) (fun _ hx _ hy => S.exponent_engel p power hx hy) a
    (fun i => AddSubgroup.subset_closure (h i))
  exact associative_bound a (p := p)
    (fun n _ e => S.atom_power power (S.row_atoms a h n e)) nil

end System
end Engel.Graded
