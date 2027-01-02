module

public import Engel.RunParsing

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i a b : Bool} {n : ℕ} {g : Words} {P : ℕ → Words → Prop} {t : Tape}

def Reads (i : Bool) (P : ℕ → Words → Prop) (g : Words) (t : Tape) :=
  Front i t ∧ ∀ k s j p q, t = p ++ (tagRun k s j ++ q) →
    k = i ∧ s = false ∧ P j (g * mk p)

theorem Reads.prepend (r : Reads i P (g * mk (stripe i a b n)) t)
    (front : Front i (stripe i a b n ++ t))
    (hit : ∀ j, n = 4*j+3 → b = false ∧ P j g) :
    Reads i P g (stripe i a b n ++ t) := by
  refine ⟨front,fun k s j p q e => ?_⟩
  rcases parse_stripe r.1 e with ⟨rfl,rfl,h,rfl⟩|⟨u,rfl,eq⟩
  · rw [show mk ([] : Tape) = 1 by rfl,mul_one]
    exact ⟨rfl,hit j h⟩
  rw [← mul_mk,← mul_assoc]
  exact r.2 _ _ _ _ _ eq

theorem Reads.chunk (r : Reads i P (g * mk (Cayley.chunk i n)) t)
    (hit : P n (g * mk (first i n))) :
    Reads i P g (Cayley.chunk i n ++ t) := by
  rw [Cayley.chunk,first,← mul_mk,← mul_mk,← mul_mk,← mul_assoc,← mul_assoc,← mul_assoc] at r
  rw [Cayley.chunk,first,List.append_assoc,List.append_assoc,List.append_assoc]
  have a := r.prepend front_stripe (fun j h => by omega)
  have b := a.prepend front_stripe (fun j h => by
    have : j = n := by omega
    subst j
    rw [mul_assoc, mul_mk]; exact ⟨rfl,hit⟩)
  exact (b.prepend front_stripe (fun j h => by omega)).prepend front_stripe (fun j h => by omega)

theorem Reads.tape (r : Reads i P (g * mk (Cayley.tape i n)) t)
    (hit : ∀ j < n, P j (g * mk (Cayley.tape i j ++ first i j)))
    (guard : n = 0 → ∀ d u, t ≠ (i,d)::(i,d)::u) :
    Reads i P g (Cayley.tape i n ++ t) := by
  induction n generalizing t with
  | zero =>
    change Reads i P (g * mk (stripe i true true 0)) t at r
    refine r.prepend ?_ (by intro j h; omega)
    refine ⟨by simp [stripe],?_⟩
    intro d u e
    change (i,true)::t = _ at e
    exact guard rfl d u (List.cons.inj e).2
  | succ n ih =>
    rw [Cayley.tape,← mul_mk,← mul_assoc] at r
    rw [Cayley.tape,List.append_assoc]
    apply ih (r.chunk (by rw [mul_assoc,mul_mk]; exact hit n (by omega)))
      (fun j l => hit j (by omega))
    intro _ d u
    simp [Cayley.chunk,first,stripe,List.replicate_succ]

theorem run_location {m N : ℕ} (pos : 0 < m) {k s : Bool} {j : ℕ} {p q : Tape}
    (e : copies i m N = p ++ (tagRun k s j ++ q)) :
    k = i ∧ s = false ∧ ∃ z : ℕ, mk p = initial i m ^ z * mk (tape i j ++ first i j) := by
  let B := fun j x => ∃ z : ℕ, x = initial i m ^ z * mk (tape i j ++ first i j)
  have aux (n z : ℕ) : Reads i B (initial i m ^ z) (copies i m n) := by
    induction n generalizing z with
    | zero =>
      refine ⟨⟨by simp [copies],by simp [copies]⟩,?_⟩
      simp [copies,tagRun]
    | succ n ih =>
      rw [copies,List.replicate_succ,List.flatten_cons]
      have h := ih (z+1)
      rw [pow_succ] at h
      apply Reads.tape (P := B)
      · rwa [tape_value]
      · exact fun j _ => ⟨z,rfl⟩
      intro bad; omega
  have r := (aux N 0).2 k s j p q e
  rwa [pow_zero,one_mul] at r

end Engel.Cayley
