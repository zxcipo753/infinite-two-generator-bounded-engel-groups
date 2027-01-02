module

public import Engel.SandwichSpan

@[expose] public section

namespace Engel.Quadratic
open Thin
variable {𝕜 L : Type} [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
  {p : ℕ} [Fact p.Prime] [LieAlgebra (ZMod p) L]

open Standard Local

theorem common [Nontrivial L] (big : 2 < p) (S : Set L) (fin : S.Finite)
    (h : ∀ x ∈ S, Sandwich x) : ∃ v : L, v ≠ 0 ∧ ∀ x ∈ S, ⁅x,v⁆ = 0 := by
  classical
  let := fin.fintype
  let : LinearOrder S := LinearOrder.lift' _ (Fintype.equivFin S).injective
  let f : S → L := Subtype.val
  obtain ⟨n,e⟩ := sandwich_bound (α := S) (L := L) p big
  have nil := e f (fun i => h i i.property)
  clear e
  induction n with
  | zero =>
    obtain ⟨v,ne⟩ := exists_ne (0 : L)
    exact (ne (DFunLike.congr_fun (nil [] rfl) v)).elim
  | succ n ih =>
    by_cases t : ∀ w : List S, w.length = n → value (left p ∘ f) w = 0
    · exact ih t
    push Not at t
    obtain ⟨w,l,ne⟩ := t
    obtain ⟨v,k⟩ : ∃ v, value (left p ∘ f) w v ≠ 0 := by
      by_contra! bad
      exact ne (LinearMap.ext bad)
    refine ⟨_,k,fun x hx => ?_⟩
    have u := nil ([⟨x,hx⟩] ++ w) (by simp [l])
    rw [value_append,value_single] at u
    exact DFunLike.congr_fun u v

theorem active_span [Infinite 𝕜] [Nontrivial L] (big : 2 < p)
    {S : Set L} (f : Flexible 𝕜 S) (h : ∀ x ∈ S, Sandwich x) : Active f.ideal := by
  classical
  intro T fin sub
  have sup : ∀ x ∈ T, ∃ F : Set L, F.Finite ∧ F ⊆ S ∧
      ∀ v : L, (∀ y ∈ F, ⁅y,v⁆ = 0) → ⁅x,v⁆ = 0 :=
    fun x e => finite_support (𝕜 := 𝕜) (sub e)
  choose! F u r t using sup
  obtain ⟨v,nz,c⟩ := common big _ (fin.biUnion u) (fun x e => by
    obtain ⟨y,m,i⟩ := Set.mem_iUnion₂.mp e
    exact h x (r y m i))
  exact ⟨v,nz,fun x m => t x m v (fun y b => c y (Set.mem_iUnion₂.mpr ⟨x,m,b⟩))⟩

end Engel.Quadratic
