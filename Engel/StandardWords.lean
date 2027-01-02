module

public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Zorn

@[expose] public section

namespace Engel.Standard
open List
variable {α : Type} [LinearOrder α]

theorem minimum {S : Set α} (fin : S.Finite) (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, x ≤ y := by
  have e : fin.toFinset.Nonempty := by simpa using ne
  exact ⟨_,fin.mem_toFinset.mp (Finset.min'_mem _ e),
    fun y h => Finset.min'_le _ y (fin.mem_toFinset.mpr h)⟩

theorem least (w : List α) : [] ≤ w := by
  cases w with
  | nil => exact le_rfl
  | cons x t => exact (nil_lt_cons x t).le

theorem take_mono {x y : List α} (h : x ≤ y) (n : ℕ) : x.take n ≤ y.take n := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil => exact least _
    | cons x l =>
      cases y with
      | nil => exact ((nil_lt_cons _ _).not_ge h).elim
      | cons y r =>
        rcases h.eq_or_lt with e|e
        · rw [e]
        rcases cons_lt_cons_iff.mp e with l|⟨rfl,g⟩
        · exact (cons_lt_cons_iff.mpr (.inl l)).le
        exact cons_le_cons _ (ih g.le)

theorem append_strict {x y : List α} (h : x < y) (size : y.length ≤ x.length)
    (u v : List α) : x ++ u < y ++ v := by
  by_contra! e
  have t := take_mono e y.length
  rw [take_left,take_append_of_le_length size] at t
  have pref (n : ℕ) (a : List α) : a.take n ≤ a := by
    induction n generalizing a with
    | zero => exact least _
    | succ n ih =>
      cases a with
      | nil => simp
      | cons a l => exact cons_le_cons _ (ih l)
  exact h.not_ge (t.trans (pref _ _))

theorem cancel_left {x y : List α} (u : List α) (e : u ++ x < u ++ y) : x < y := by
  induction u with
  | nil => exact e
  | cons a l ih =>
    rw [cons_append,cons_append,cons_lt_cons_iff] at e
    exact ih ((e.resolve_left (lt_irrefl _)).2)

theorem extend_left {x y : List α} (h : x < y) (u : List α) : u ++ x < u ++ y := by
  induction u with
  | nil => exact h
  | cons a l ih => exact cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

def Good (w : List α) : Prop :=
  w ≠ [] ∧ ∀ u v : List α, u ≠ [] → v ≠ [] → w = u ++ v → w < v

theorem factor {w : List α} (h : Good w) (long : 1 < w.length) :
    ∃ a b, Good a ∧ Good b ∧ w = a ++ b ∧ w < b ++ a := by
  let S := {b : List α | b ≠ [] ∧ ∃ a, a ≠ [] ∧ w = a ++ b}
  have fin : S.Finite := by
    apply (List.finite_toSet w.tails).subset
    rintro b ⟨_,a,_,rfl⟩
    exact (mem_tails _ _).mpr ⟨a,rfl⟩
  have ne : S.Nonempty := by
    cases w with
    | nil => simp at long
    | cons a b => exact ⟨b,length_pos_iff.mp (by simpa using long),[a],by simp,rfl⟩
  obtain ⟨b,⟨hb,a,ha,rfl⟩,small⟩ := minimum fin ne
  refine ⟨a,b,⟨ha,?_⟩,⟨hb,?_⟩,rfl,?_⟩
  · intro u c hu hc e
    have t := h.2 u (c ++ b) hu (by simp [hc]) (by rw [e,append_assoc])
    have r := take_mono t.le c.length
    have le : c.length ≤ a.length := by rw [e,length_append]; omega
    rw [take_append_of_le_length le,take_left] at r
    by_contra! bad
    have z := take_mono bad c.length
    rw [take_length] at z
    have pre : c <+: a := prefix_iff_eq_take.mpr (le_antisymm z r)
    obtain ⟨d,hd⟩ := pre
    have nd : d ≠ [] := by
      intro nil
      have l := congrArg List.length hd
      rw [e,nil,length_append,length_append,length_nil] at l
      have := length_pos_iff.mpr hu
      omega
    have q := small (d ++ b) ⟨by simp [hb],c,hc,by rw [← hd,append_assoc]⟩
    rw [← hd,append_assoc] at t
    exact q.not_gt (cancel_left _ t)
  · intro u v hu hv e
    have t := small v ⟨hv,a++u,by simp [ha],by rw [e,append_assoc]⟩
    exact lt_of_le_of_ne t (by
      intro f
      have l := congrArg List.length e
      rw [f,length_append] at l
      have := length_pos_iff.mpr hu
      omega)
  have t := h.2 a b ha hb rfl
  simpa using append_strict t (by simp) [] a

end Engel.Standard
