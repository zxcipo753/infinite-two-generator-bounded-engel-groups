module

public import Engel.PolynomialDescent
public import Engel.CriticalSandwich

@[expose] public section

namespace Engel.Quadratic
open Thin
variable {𝕜 L : Type} [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
  {p : ℕ} [Fact p.Prime] [LieAlgebra (ZMod p) L]

theorem flexible_sandwiches (𝕜 : Type) [Field 𝕜] [LieAlgebra 𝕜 L] [Nontrivial L]
    (big : 5 < p) (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0) :
    ∃ S : Set L, Flexible 𝕜 S ∧ (∃ x ∈ S, x ≠ (0:L)) ∧ ∀ x ∈ S, Sandwich x := by
  classical
  obtain ⟨x,ne⟩ := exists_ne (0:L)
  obtain ⟨T,f,nz,c⟩ := flexible_cube big (p-1) (by omega) (flexible_univ 𝕜)
    ⟨x,Set.mem_univ _,ne⟩ (fun a _ b => (left_pow _ _ _).trans (nil a b))
  have e : ∃ n, ∀ z ∈ T, ∀ y : L, imagePower n z y = 0 :=
    ⟨p-1,fun z _ y => nil ⁅z,y⁆ ⁅z,⁅z,y⁆⁆⟩
  have small := Nat.find_min' e (show ∀ z ∈ T, ∀ y, imagePower (p-1) z y = 0 from
    fun _ _ _ => nil _ _)
  have s := Nat.find_spec e
  cases h : Nat.find e with
  | zero =>
    rw [h] at s
    exact ⟨T,f,nz,fun z m => sandwich_of_square (p := p) (by omega) (s z m)⟩
  | succ n =>
    rw [h] at s small
    have r := Nat.find_min e (show n < Nat.find e by omega)
    push Not at r
    obtain ⟨z,m,y,t⟩ := r
    have u := f.transform (imagePower n) (fun a b => (a.lie b).iterate (a.lie (a.lie b)) n)
    refine ⟨_,u,⟨_,⟨z,m,y,rfl⟩,t⟩,?_⟩
    rintro _ ⟨w,j,b,rfl⟩
    exact image_sandwich (c w j) (by omega) (s w j) b

def Flexible.ideal [Infinite 𝕜] {S : Set L} (f : Flexible 𝕜 S) : LieIdeal 𝕜 L where
  toSubmodule := Submodule.span 𝕜 S
  lie_mem := by
    intro b x hx
    change x ∈ Submodule.span 𝕜 S at hx
    change ⁅b,x⁆ ∈ Submodule.span 𝕜 S
    induction hx using Submodule.span_induction with
    | mem x e =>
      obtain ⟨_,u,g⟩ := f x e b
      exact u.in_span e g
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ a b => rw [lie_add]; exact add_mem a b
    | smul _ _ _ a => rw [lie_smul]; exact Submodule.smul_mem _ _ a

theorem finite_support {S : Set L} {x : L} (m : x ∈ Submodule.span 𝕜 S) :
    ∃ T : Set L, T.Finite ∧ T ⊆ S ∧ ∀ v : L, (∀ y ∈ T, ⁅y,v⁆ = 0) → ⁅x,v⁆ = 0 := by
  induction m using Submodule.span_induction with
  | mem x e => exact ⟨{x},Set.finite_singleton _,Set.singleton_subset_iff.mpr e,fun v h => h x rfl⟩
  | zero => exact ⟨∅,Set.finite_empty,Set.empty_subset _,fun _ _ => zero_lie _⟩
  | add x y _ _ a b =>
    obtain ⟨U,f,i,j⟩ := a
    obtain ⟨V,g,k,t⟩ := b
    refine ⟨_,f.union g,Set.union_subset i k,fun v h => ?_⟩
    rw [add_lie,j _ (fun _ u => h _ (.inl u)),t _ (fun _ u => h _ (.inr u)),add_zero]
  | smul a x _ h =>
    obtain ⟨U,f,i,j⟩ := h
    exact ⟨U,f,i,fun v t => by rw [smul_lie,j _ t,smul_zero]⟩

end Engel.Quadratic
