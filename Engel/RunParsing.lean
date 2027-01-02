module

public import Engel.InitialTape

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i a b k s : Bool} {j n : ℕ} {p q t : Tape}

def Front (i : Bool) (t : Tape) : Prop :=
  (∀ c d u, t = (c,d)::u → c = i) ∧
  (∀ d u, t ≠ (i,d)::(i,d)::(i,d)::u)

theorem front_stripe : Front i (stripe i a b (n+1) ++ t) := by
  unfold Front stripe
  rw [List.replicate_succ]
  simp

theorem run_length {x : Letter} {m : ℕ} (l : ∀ z, p ≠ x::z) (r : ∀ z, q ≠ x::z)
    (h : List.replicate n x ++ p = List.replicate m x ++ q) : n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append] at h
      exact False.elim (l _ h)
  | succ n ih =>
    cases m with
    | zero =>
      rw [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append] at h
      exact False.elim (r _ h.symm)
    | succ m =>
      rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
        List.cons.injEq] at h
      exact congrArg Nat.succ (ih h.2)

theorem run_exact (front : Front i t)
    (h : List.replicate n (!i,b) ++ t =
      List.replicate (4*j+3) (!i,s) ++ (i,false)::q) :
    n = 4*j+3 ∧ b = s := by
  cases n with
  | zero =>
    rw [List.replicate_zero,List.nil_append,List.replicate_succ,List.cons_append] at h
    have := front.1 _ _ _ h
    simp at this
  | succ n =>
    have d := h
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
      List.cons.injEq] at d
    have e : b = s := congrArg Prod.snd d.1
    subst s
    refine ⟨run_length ?_ ?_ h,rfl⟩
    · intro z f
      have := front.1 _ _ _ f
      simp at this
    simp

theorem no_internal (front : Front i t)
    (h : List.replicate (n+1) (!i,b) ++ t = tagRun k s j ++ q) : False := by
  rw [tagRun,stripe,List.replicate_succ,List.cons_append,List.cons_append,List.cons_append,
    List.cons.injEq] at h
  have e : k = !i := (congrArg Prod.fst h.1).symm
  subst k
  have d := h.2
  rw [Bool.not_not,List.append_assoc] at d
  cases n with
  | zero =>
    rw [List.replicate_zero,List.nil_append,List.replicate_succ,List.replicate_succ,
      List.replicate_succ,List.cons_append,List.cons_append,List.cons_append] at d
    exact front.2 s _ d
  | succ n =>
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
      List.cons.injEq] at d
    have t := congrArg Prod.fst d.1
    simp at t

theorem parse_stripe (front : Front i t)
    (h : stripe i a b n ++ t = p ++ (tagRun k s j ++ q)) :
    (p = [] ∧ k = i ∧ n = 4*j+3 ∧ b = s) ∨
    ∃ u, p = stripe i a b n ++ u ∧ t = u ++ (tagRun k s j ++ q) := by
  rcases List.append_eq_append_iff.mp h with e|⟨w,eq,tail⟩
  · exact Or.inr e
  cases w with
  | nil =>
    rw [List.append_nil] at eq
    exact Or.inr ⟨[],by simp [eq],by simpa using tail.symm⟩
  | cons x w =>
    cases p with
    | nil =>
      left
      rw [List.nil_append] at h
      rw [stripe,tagRun,stripe,List.cons_append,List.cons_append,List.cons_append,List.cons.injEq] at h
      have d : k = i := (congrArg Prod.fst h.1).symm
      subst k
      refine ⟨rfl,rfl,run_exact (q := q) front ?_⟩
      simpa only [List.append_assoc,List.singleton_append] using h.2
    | cons y p =>
      rw [stripe,List.cons_append,List.cons.injEq] at eq
      have e := (List.append_eq_replicate_iff.mp eq.2.symm).2.2
      rw [e,List.length_cons] at tail
      exact False.elim (no_internal front tail.symm)

end Engel.Cayley
