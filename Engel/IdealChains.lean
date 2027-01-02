module

public import Engel.Sandwich
public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Order.Zorn

@[expose] public section

namespace Engel.Local
variable {𝕜 : Type} [Field 𝕜] {L : Type} [LieRing L] [LieAlgebra 𝕜 L]

/-- The union of a nonempty chain contains each finite subset at a single step. -/
theorem chain_bound (C : Set (LieIdeal 𝕜 L)) (ch : IsChain (· ≤ ·) C)
    (ne : C.Nonempty) :
    ∃ I : LieIdeal 𝕜 L, (∀ N ∈ C, N ≤ I) ∧
    ∀ S : Set L, S.Finite → S ⊆ I → ∃ N ∈ C, S ⊆ N := by
  let I : LieIdeal 𝕜 L :=
    { carrier := {x | ∃ N ∈ C, x ∈ N}
      zero_mem' := ⟨_,ne.choose_spec,zero_mem _⟩
      add_mem' := by
        rintro a b ⟨N,h,x⟩ ⟨M,g,y⟩
        obtain ⟨U,t,i,j⟩ := ch.directedOn N h M g
        exact ⟨_,t,add_mem (i x) (j y)⟩
      smul_mem' := by
        rintro r a ⟨N,h,x⟩
        exact ⟨_,h,N.smul_mem r x⟩
      lie_mem := by
        rintro a b ⟨N,h,x⟩
        exact ⟨_,h,N.lie_mem x⟩ }
  refine ⟨I,fun N h _ x => ⟨_,h,x⟩,?_⟩
  intro S fin
  induction S,fin using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨_,ne.choose_spec,Set.empty_subset _⟩
  | @insert a S _ _ ih =>
    intro le
    obtain ⟨⟨M,g,y⟩,m⟩ := Set.insert_subset_iff.mp le
    obtain ⟨N,h,x⟩ := ih m
    obtain ⟨U,t,i,j⟩ := ch.directedOn N h M g
    exact ⟨U,t,Set.insert_subset_iff.mpr ⟨j y,fun _ e => i (x e)⟩⟩

def Active (N : LieIdeal 𝕜 L) : Prop :=
  ∀ S : Set L, S.Finite → S ⊆ N → ∃ v : L, v ≠ 0 ∧ ∀ x ∈ S, ⁅x,v⁆ = 0

theorem maximal_active {N : LieIdeal 𝕜 L} (h : Active N) :
    ∃ M, N ≤ M ∧ Maximal Active M := by
  apply zorn_le_nonempty₀ {U | Active U} _ N h
  intro C sub ch y hy
  obtain ⟨I,b,f⟩ := chain_bound C ch ⟨y,hy⟩
  refine ⟨I,?_,b⟩
  intro S fin le
  obtain ⟨M,m,s⟩ := f S fin le
  exact (show Active M from sub m) S fin s

end Engel.Local
