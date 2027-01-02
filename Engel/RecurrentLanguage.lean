module

public import Engel.StandardWords
public import Mathlib.Data.Set.Finite.List

@[expose] public section

namespace Engel.Standard
open List
variable {α : Type} {S : Set (List α)}

def Closed (S : Set (List α)) := ∀ ⦃u v⦄, u <:+: v → v ∈ S → u ∈ S

structure Long (S : Set (List α)) : Prop where
  closed : Closed S
  all : ∀ n : ℕ, ∃ w ∈ S, w.length = n

theorem minimal_long [Finite α] (h : Long S) : ∃ T ⊆ S, Minimal Long T := by
  apply zorn_superset_nonempty {T | Long T} _ S h
  intro C sub ch ne
  refine ⟨⋂₀ C,⟨?_,?_⟩,fun U hu => Set.sInter_subset_of_mem hu⟩
  · intro u v e m
    exact Set.mem_sInter.mpr fun T ht =>
      (show Long T from sub ht).closed e (Set.mem_sInter.mp m T ht)
  intro n
  by_contra bad
  have exclude (V : Set (List α)) (fin : V.Finite) (le : ∀ w ∈ V, w.length = n) :
      ∃ T ∈ C, ∀ w ∈ V, w ∉ T := by
    induction V,fin using Set.Finite.induction_on with
    | empty => exact ⟨_,ne.choose_spec,by simp⟩
    | @insert a V _ _ ih =>
      obtain ⟨T,t,ht⟩ := ih (fun w m => le w (.inr m))
      have na : a ∉ ⋂₀ C := fun e => bad ⟨a,e,le _ (.inl rfl)⟩
      simp only [Set.mem_sInter,not_forall] at na
      obtain ⟨U,u,k⟩ := na
      have lower : ∃ B ∈ C, B ⊆ T ∧ B ⊆ U := by
        rcases ch.total t u with i|i
        · exact ⟨T,t,Set.Subset.rfl,i⟩
        exact ⟨U,u,i,Set.Subset.rfl⟩
      obtain ⟨B,b,i,j⟩ := lower
      refine ⟨B,b,?_⟩
      rintro _ (rfl|g) l
      · exact k (j l)
      exact ht _ g (i l)
  obtain ⟨T,t,m⟩ := exclude _ (finite_length_eq α n) (fun _ e => e)
  obtain ⟨w,hw,g⟩ := (show Long T from sub t).all n
  exact m w g hw

namespace Recurrent
variable (h : Minimal Long S)
include h

theorem after {u} (hu : u ∈ S) : ∃ a, u ++ [a] ∈ S := by
  let T := {w : List α | ∃ a, w ++ [a] ∈ S}
  have long : Long T := by
    constructor
    · rintro w v ⟨x,y,rfl⟩ ⟨a,e⟩
      cases y with
      | nil => exact ⟨a,h.1.closed ⟨x,[],by simp⟩ e⟩
      | cons b y => exact ⟨b,h.1.closed ⟨x,y++[a],by simp⟩ e⟩
    intro n
    obtain ⟨w,m,l⟩ := h.1.all (n+1)
    cases w using reverseRecOn with
    | nil => simp at l
    | append_singleton w a => exact ⟨w,⟨a,m⟩,by simpa using l⟩
  exact h.2 long (by rintro w ⟨a,m⟩; exact h.1.closed infix_append_left m) hu

theorem extension {u} (hu : u ∈ S) {n} (le : u.length ≤ n) :
    ∃ w ∈ S, w.length = n ∧ u <+: w := by
  induction n,le using Nat.le_induction with
  | base => exact ⟨_,hu,rfl,⟨[],by simp⟩⟩
  | succ n _ ih =>
    obtain ⟨w,m,l,t⟩ := ih
    obtain ⟨a,k⟩ := after h m
    exact ⟨_,k,by simp [l],t.trans ⟨[a],rfl⟩⟩

theorem repeat_word {u} (hu : u ∈ S) : ∃ n, ∀ w ∈ S, w.length = n → u <:+: w := by
  by_contra! bad
  let T := {w ∈ S | ¬ u <:+: w}
  have long : Long T := by
    refine ⟨?_,fun n => ?_⟩
    · exact fun _ _ e m => ⟨h.1.closed e m.1,fun q => m.2 (q.trans e)⟩
    obtain ⟨w,m,l,b⟩ := bad n
    exact ⟨w,⟨m,b⟩,l⟩
  exact (show u ∈ T from h.2 long (fun _ t => t.1) hu).2 ⟨[],[],by simp⟩

end Recurrent
end Engel.Standard
