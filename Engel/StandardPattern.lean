module

public import Engel.LeastPrefixes

@[expose] public section

namespace Engel.Standard
open List
variable {α : Type} {S : Set (List α)}
variable [LinearOrder α] {u v w : List α}

inductive Pattern : List α → Prop
  | square (x : α) : Pattern [x,x]
  | outside (x : α) {c : List α} : Good c → Pattern (x :: (c ++ [x]))
  | inside (x : α) {c : List α} : Good c → Pattern (c ++ [x] ++ c)

theorem first_repeat (h : Minimal Long S) (f : First S u) [Finite α] :
    ∃ a, a ≠ [] ∧ First S (a ++ u) := by
  obtain ⟨n,t⟩ := Recurrent.repeat_word h f.1
  obtain ⟨w,e,l⟩ := first_exists h.1 (n+1)
  cases w with
  | nil => simp at l
  | cons x w =>
    obtain ⟨a,b,r⟩ := t w (h.1.closed (show w <:+ x::w from ⟨[x],rfl⟩).isInfix e.1)
      (by simpa using l)
    exact ⟨x::a,by simp,e.initial h ⟨b,by simp [← r]⟩⟩

theorem pattern [Finite α] (long : Long S) : ∃ w ∈ S, Pattern w := by
  classical
  obtain ⟨T,le,h⟩ := minimal_long long
  obtain ⟨M,prev⟩ := predecessor_bound h
  obtain ⟨u,f,l⟩ := first_exists h.1 (M+1)
  have ex : ∃ n, ∃ a, a.length = n ∧ a ≠ [] ∧ First T (a ++ u) := by
    obtain ⟨a,h₁,h₂⟩ := first_repeat h f
    exact ⟨_,_,rfl,h₁,h₂⟩
  obtain ⟨a,eq,ne,g⟩ := Nat.find_spec ex
  cases a using reverseRecOn with
  | nil => exact (ne rfl).elim
  | append_singleton b x =>
    have fb := g.initial h (show b ++ [x] <+: b ++ [x] ++ u from ⟨u,rfl⟩)
    have z := prev x u f (by omega) (h.1.closed
      (show x :: u <:+ b ++ [x] ++ u from ⟨b,by simp⟩).isInfix g.1) _ fb
    by_cases empty : b = []
    · rw [empty] at z
      exact ⟨_,le z,.square x⟩
    have pre := fb.initial h (show b <+: b ++ [x] from ⟨[x],rfl⟩)
    obtain good | ⟨c,k,p,s,q⟩ := pre.border h empty
    · exact ⟨_,le z,.outside x good⟩
    obtain ⟨d,r⟩ := s
    have first := pre.initial h p
    rcases le_total c.length u.length with a|a
    · obtain ⟨t,j⟩ := first.nested f h a
      have infx : c ++ [x] ++ c <:+: b ++ [x] ++ u := ⟨d,t,by rw [← j,← r]; simp⟩
      exact ⟨_,le (h.1.closed infx g.1),.inside x k⟩
    obtain ⟨t,j⟩ := f.nested first h a
    have lt : d.length < Nat.find ex := by
      rw [← r,length_append] at q
      rw [← r,length_append,length_append] at eq
      omega
    have nd : d ≠ [] := by
      intro e
      rw [← r,e,nil_append] at q
      exact (lt_irrefl _ q)
    have new : First T (d ++ u) := pre.initial h ⟨t,by rw [append_assoc,j,r]⟩
    exact (Nat.find_min ex lt ⟨d,rfl,nd,new⟩).elim

end Engel.Standard
