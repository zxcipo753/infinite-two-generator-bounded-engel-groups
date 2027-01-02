module

public import Engel.RecurrentLanguage

@[expose] public section

namespace Engel.Standard
open List
variable {α : Type} {S : Set (List α)}
variable [LinearOrder α] {u v w : List α}

def First (S : Set (List α)) (w : List α) :=
  w ∈ S ∧ ∀ v ∈ S, v.length = w.length → w ≤ v

theorem first_exists [Finite α] (h : Long S) (n) : ∃ w, First S w ∧ w.length = n := by
  let V := {w ∈ S | w.length = n}
  have fin : V.Finite := (finite_length_eq α n).subset (fun _ e => e.2)
  obtain ⟨x,e,t⟩ := h.all n
  obtain ⟨w,⟨m,l⟩,k⟩ := minimum fin ⟨x,e,t⟩
  exact ⟨w,⟨m,fun v j r => k _ ⟨j,r.trans l⟩⟩,l⟩

theorem First.initial (f : First S w) (h : Minimal Long S) (pre : u <+: w) :
    First S u := by
  refine ⟨h.1.closed pre.isInfix f.1,?_⟩
  intro v m e
  obtain ⟨z,t,l,p⟩ := Recurrent.extension h m (e.trans_le pre.length_le)
  have b := take_mono (f.2 z t l) u.length
  rw [← prefix_iff_eq_take.mp pre,← e,← prefix_iff_eq_take.mp p] at b
  exact b

theorem First.nested (f : First S u) (g : First S w) (h : Minimal Long S)
    (l : u.length ≤ w.length) : u <+: w := by
  have t := g.initial h (take_prefix u.length w)
  have e : (take u.length w).length = u.length := by simp [min_eq_left l]
  exact prefix_iff_eq_take.mpr (le_antisymm (f.2 _ t.1 e) (t.2 _ f.1 e.symm))

theorem First.border (h : Minimal Long S) (f : First S w) (nw : w ≠ []) :
    Good w ∨ ∃ c, Good c ∧ c <+: w ∧ c <:+ w ∧ c.length < w.length := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases g : Good w
    · exact .inl g
    unfold Good at g
    push Not at g
    obtain ⟨a,b,ha,hb,e,t⟩ := g nw
    have suf : b <:+ w := ⟨a,e.symm⟩
    have lt : b.length < w.length := by rw [e,length_append]; have := length_pos_iff.mpr ha; omega
    have pref : b <+: w := by
      have j := f.initial h (take_prefix b.length w)
      have m := j.2 b (h.1.closed suf.isInfix f.1) (by simp [min_eq_left lt.le])
      have k := take_mono t b.length
      rw [take_length] at k
      exact prefix_iff_eq_take.mpr (le_antisymm k m)
    right
    rcases ih b lt (f.initial h pref) hb with y|⟨c,z,p,s,q⟩
    · exact ⟨_,y,pref,suf,lt⟩
    exact ⟨c,z,p.trans pref,s.trans suf,q.trans lt⟩

theorem predecessor_bound [Finite α] (h : Minimal Long S) :
    ∃ M : ℕ, ∀ (a : α) (u : List α), First S u → M ≤ u.length → a :: u ∈ S →
      ∀ v, First S v → a :: v ∈ S := by
  suffices ∀ T : Set α, T.Finite → ∃ M : ℕ, ∀ a ∈ T, ∀ u : List α, First S u →
      M ≤ u.length → a :: u ∈ S → ∀ v, First S v → a :: v ∈ S by
    simpa using this _ Set.finite_univ
  intro T fin
  induction T,fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a T _ _ ih =>
    obtain ⟨M,prev⟩ := ih
    by_cases t : ∀ v, First S v → a :: v ∈ S
    · refine ⟨M,?_⟩
      rintro b (rfl|k)
      · exact fun _ _ _ _ => t
      exact prev b k
    push Not at t
    obtain ⟨v,p,r⟩ := t
    refine ⟨M+v.length,?_⟩
    rintro b (rfl|k) u f le m
    · obtain ⟨w,g⟩ := p.nested f h (by omega)
      exact (r (h.1.closed (show b :: v <+: b :: u from ⟨w,by rw [cons_append,g]⟩).isInfix m)).elim
    exact prev b k u f (by omega) m

end Engel.Standard
