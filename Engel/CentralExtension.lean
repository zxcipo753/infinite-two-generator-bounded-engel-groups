module

public import Engel.IdealChains

@[expose] public section

namespace Engel.Local
variable {𝕜 : Type} [Field 𝕜] {L : Type} [LieRing L] [LieAlgebra 𝕜 L]

variable {N : LieIdeal 𝕜 L} {x : L}

theorem extra_vector {m : ℕ}
    (input : ∀ S : Set L, S.Finite → S ⊆ N → ∃ v : L,
      v ≠ 0 ∧ (∀ y ∈ S, ⁅y,v⁆ = 0) ∧ (fun u => ⁅x,u⁆)^[m] v = 0)
    (S : Set L) (fin : S.Finite) (le : S ⊆ N) :
    ∃ v : L, v ≠ 0 ∧ (∀ y ∈ S, ⁅y,v⁆ = 0) ∧ ⁅x,v⁆ = 0 := by
  induction m with
  | zero =>
    obtain ⟨_,ne,_,e⟩ := input S fin le
    exact (ne e).elim
  | succ m ih =>
    by_contra bad
    apply bad
    apply ih
    intro T ht lt
    let F := S ∪ T ∪ (fun a : L => ⁅x,a⁆) '' T
    have sub : F ⊆ N := by
      rintro _ ((h|h)|⟨z,h,rfl⟩)
      · exact le h
      · exact lt h
      exact N.lie_mem (lt h)
    obtain ⟨v,ne,h,e⟩ := input F ((fin.union ht).union (ht.image _)) sub
    have nz : ⁅x,v⁆ ≠ 0 := fun t => bad ⟨v,ne,fun y hy => h y (.inl (.inl hy)),t⟩
    refine ⟨_,nz,?_,e⟩
    intro y hy
    have a := h y (.inl (.inr hy))
    have b := h ⁅x,y⁆ (.inr ⟨y,hy,rfl⟩)
    rw [lie_lie,a,lie_zero,zero_sub,neg_eq_zero] at b
    exact b

def adjoin (N : LieIdeal 𝕜 L) (x : L) (h : ∀ y : L, ⁅y,x⁆ ∈ N) :
    LieIdeal 𝕜 L where
  carrier := {a | ∃ t : 𝕜, a - t • x ∈ N}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro a b ⟨t,e⟩ ⟨s,f⟩
    exact ⟨t+s,by rw [add_smul,add_sub_add_comm]; exact add_mem e f⟩
  smul_mem' := by
    rintro r a ⟨t,e⟩
    exact ⟨r*t,by rw [← smul_smul,← smul_sub]; exact N.smul_mem r e⟩
  lie_mem := by
    rintro a b ⟨t,e⟩
    refine ⟨0,?_⟩
    have w := N.lie_mem (x := a) e
    rw [lie_sub,lie_smul] at w
    simpa using add_mem w (N.smul_mem t (h a))

theorem no_extension (max : Maximal Active N) {m : ℕ}
    (nil : ∀ v : L, (fun u => ⁅x,u⁆)^[m] v = 0) (h : ∀ y : L, ⁅y,x⁆ ∈ N) : x ∈ N := by
  classical
  have le : N ≤ adjoin N x h := fun a ha => ⟨0,by simpa⟩
  have act : Active (adjoin N x h) := by
    intro S fin sub
    have hs : ∀ y ∈ S, ∃ t : 𝕜, y - t • x ∈ N := fun _ hy => sub hy
    choose! f hf using hs
    let F (y : L) := y - f y • x
    have inN : F '' S ⊆ N := by rintro _ ⟨a,e,rfl⟩; exact hf a e
    obtain ⟨v,nz,t,z⟩ := extra_vector (x := x) (m := m) (fun T e l => by
      obtain ⟨v,u,w⟩ := max.1 T e l
      exact ⟨v,u,w,nil _⟩) _ (fin.image F) inN
    refine ⟨v,nz,fun y hy => ?_⟩
    have e := t _ (Set.mem_image_of_mem F hy)
    simpa [F,sub_lie,smul_lie,z] using e
  exact max.2 act le (show x ∈ adjoin N x h from ⟨1,by simp⟩)

end Engel.Local
