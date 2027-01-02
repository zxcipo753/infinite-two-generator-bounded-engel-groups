module

public import Engel.CoordinateGroup

@[expose] public section

namespace Engel.NC
open Subgroup

variable {p : ℕ}

theorem front (a b : Bool) (w : List Bool) (f : Series p) :
    conv (mono [b]) f (a::w) = if a = b then f w else 0 := by
  have e : (mono [b] : Series p) [] = 0 := by simp [mono]
  rw [conv,e,zero_mul,zero_add]
  split
  next h =>
    rw [show (fun v => (mono [b] : Series p) (a::v)) = mono [] by funext v; simp [h,mono]]
    exact (conv_one f w).1
  next h =>
    rw [show (fun v => (mono [b] : Series p) (a::v)) = 0 by funext v; simp [h,mono]]
    exact (conv_zero f w).1

theorem back (a b : Bool) (w : List Bool) (f : Series p) :
    conv f (mono [b]) (w ++ [a]) = if a = b then f w else 0 := by
  induction w generalizing f with
  | nil => by_cases h : a = b <;> simp [conv,mono,h]
  | cons t w ih =>
    rw [List.cons_append,conv,ih]
    simp [mono]

variable (s : Size)

def coef (u : U s) := coeff (ev s u)

theorem constant (u : U s) : coef s u [] = 1 := by
  have h := aug s u [] (by decide)
  rw [coeff_sub,Pi.sub_apply,coeff_one,sub_eq_zero] at h
  exact h

theorem identity (b : Bool) (w : List Bool) : coef s 1 (b::w) = 0 := by
  simp [coef,coeff_one,mono]

theorem letter_left (a b : Bool) (u : U s) (w : List Bool) (h : w.length < s.c) :
    coef s (gen s b * u) (a::w) = coef s u (a::w) +
      if a = b then coef s u w else 0 := by
  have hl : (a::w).length ≤ s.c := h
  unfold coef
  rw [map_mul,ev_gen,add_mul,one_mul,coeff_add,Pi.add_apply,coeff_mul _ _ _ hl]
  rw [X,conv_congr (f' := mono [b]) (g' := coeff (ev s u)) _ (fun v hv =>
    read_cut _ _ (hv.trans hl)) (fun _ _ => rfl),front]

theorem letter_right (a b : Bool) (u : U s) (w : List Bool) (h : w.length < s.c) :
    coef s (u * gen s b) (w ++ [a]) = coef s u (w ++ [a]) +
      if a = b then coef s u w else 0 := by
  have hl : (w ++ [a]).length ≤ s.c := by simp; omega
  unfold coef
  rw [map_mul,ev_gen,mul_add,mul_one,coeff_add,Pi.add_apply,coeff_mul _ _ _ hl]
  rw [X,conv_congr (f' := coeff (ev s u)) (g' := mono [b]) _ (fun _ _ => rfl)
    (fun v hv => read_cut _ _ (hv.trans hl)),back]

theorem linear (b : Bool) (u v : U s) : coef s (u*v) [b] = coef s u [b] + coef s v [b] := by
  have e := constant s u
  have f := constant s v
  unfold coef at *
  rw [map_mul,coeff_mul _ _ _ (show [b].length ≤ s.c by simp; have := s.two; omega),conv,conv,e,f]
  ring

theorem linear_gen (a b : Bool) : coef s (gen s b) [a] = if a = b then 1 else 0 := by
  simpa only [mul_one,identity,constant,zero_add] using
    letter_left s a b 1 [] (by simp; have := s.two; omega)

theorem linear_pow (b : Bool) (u : U s) (i : ℕ) :
    coef s (u^i) [b] = i * coef s u [b] := by
  induction i with
  | zero => simp [identity]
  | succ i ih => rw [pow_succ,linear,ih,Nat.cast_succ,add_mul,one_mul]

theorem linear_conj (b : Bool) (u v : U s) : coef s (v*u*v⁻¹) [b] = coef s u [b] := by
  have e := linear s b v v⁻¹
  rw [mul_inv_cancel,identity] at e
  rw [linear,linear,add_right_comm,← e,zero_add]

theorem decompose (b : Bool) (w : List Bool) :
    w = List.replicate w.length b ∨
    ∃ (k : ℕ) (v : List Bool), w = List.replicate k b ++ (!b)::v := by
  induction w with
  | nil => exact Or.inl rfl
  | cons a w ih =>
    by_cases h : a = b
    · subst a
      rcases ih with h | ⟨k,v,h⟩
      · exact Or.inl (by rw [List.length_cons,List.replicate_succ,← h])
      exact Or.inr ⟨k+1,v,by rw [List.replicate_succ,List.cons_append,← h]⟩
    exact Or.inr ⟨0,w,by cases a <;> cases b <;> simp_all⟩

theorem mixed (b : Bool) (u : U s) (comm : Commute u (gen s b))
    (k : ℕ) (v : List Bool) (h : k + 1 + v.length < s.c) :
    coef s u (List.replicate k b ++ (!b)::v) = 0 := by
  have shift (w : List Bool) (hw : w.length < s.c) :
      coef s (gen s b * u) (w ++ [b]) = coef s u (w ++ [b]) + coef s u w := by
    rw [← comm.eq,letter_right s _ _ _ _ hw,ite_eq_left rfl]
  induction k generalizing v with
  | zero =>
    have a := shift ((!b)::v) (by simp; omega)
    rw [List.cons_append,letter_left _ _ _ _ _ (by simp; omega),ite_eq_right (by simp),add_zero] at a
    exact (add_left_cancel (a.symm.trans (add_zero _).symm))
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    have a := shift (b :: (List.replicate k b ++ (!b)::v)) (by simp; omega)
    rw [List.cons_append,letter_left _ _ _ _ _ (by simp; omega),ite_eq_left rfl,List.append_assoc,
      List.cons_append,ih _ (by simp; omega)] at a
    exact (add_left_cancel a).symm

def same (b : Bool) (u v : U s) : Prop :=
  ∀ j ≤ s.c, coef s u (List.replicate j b) = coef s v (List.replicate j b)

theorem same_step (b : Bool) {u v : U s} (h : same s b u v) :
    same s b (gen s b * u) (gen s b * v) := by
  rintro (_|j) hj
  · simp [constant]
  rw [List.replicate_succ,letter_left _ _ _ _ _ (by simp; omega),letter_left _ _ _ _ _ (by simp; omega),
    h _ (by omega),← List.replicate_succ,h _ hj]

theorem pure_match (b : Bool) (u : U s) : ∃ n : ℕ, same s b u (gen s b ^ n) := by
  apply induction s _ _ _ u
  · exact ⟨0,by rw [pow_zero]; exact fun _ _ => rfl⟩
  rintro a y ⟨n,h⟩
  by_cases he : a = b
  · subst a; exact ⟨n+1,by rw [pow_succ']; exact same_step s b h⟩
  refine ⟨n,?_⟩
  rintro (_|j) hj
  · simp [constant]
  rw [List.replicate_succ,letter_left _ _ _ _ _ (by simp; omega),ite_eq_right (Ne.symm he),add_zero,
    ← List.replicate_succ,h _ hj]

end Engel.NC
