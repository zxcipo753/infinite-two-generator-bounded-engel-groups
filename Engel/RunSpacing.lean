module

public import Engel.RunLocations

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i : Bool} {K b : ℕ} {u t : Tape}

def Tagged (i : Bool) (k : ℕ) (s : Tape) :=
  ∃ (j : ℕ) (p q : Tape), s = p ++ tagRun i false j ++ q ∧ (p ++ tagRun i false j).length ≤ k

def Spaced (i : Bool) (k : ℕ) (s : Tape) :=
  (s = [] ∨ Tagged i k s) ∧
  ∀ p r, s = p ++ r → r.length ≤ 2*k ∨ Tagged i (2*k) r

theorem Spaced.add (h : Spaced i K t) (tag : Tagged i K u) (len : u.length ≤ K) :
    Spaced i K (u ++ t) := by
  constructor
  · right
    obtain ⟨j,a,c,rfl,d⟩ := tag
    exact ⟨j,a,c ++ t,by rw [List.append_assoc _ c],d⟩
  intro p r e
  rcases List.append_eq_append_iff.mp e with ⟨v,_,f⟩|⟨v,rfl,rfl⟩
  · exact h.2 v r f
  rw [List.length_append] at len
  rcases h.1 with eq|⟨j,a,c,f,d⟩
  · left; rw [eq,List.append_nil]; omega
  right
  refine ⟨j,v++a,c,by simp only [f,List.append_assoc],?_⟩
  rw [List.append_assoc,List.length_append]
  omega

theorem chunk_tag (i : Bool) (n : ℕ) (len : (chunk i n).length ≤ K) : Tagged i K (chunk i n) := by
  have e : chunk i n = first i n ++ tagRun i false n ++ List.replicate (4*n+4) (!i,true) := by
    simp only [chunk,tagRun,stripe,List.append_assoc,List.singleton_append]
  rw [e,List.length_append] at len
  exact ⟨n,_,_,e,by omega⟩

theorem Spaced.period (h : Spaced i (16*b+1) t) (n : ℕ) (l : 0 < n) (r : n ≤ b) :
    Spaced i (16*b+1) (tape i n ++ t) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    have len : (chunk i n).length ≤ 16*b := by rw [chunk_length]; omega
    rw [tape]
    by_cases p : n = 0
    · obtain ⟨j,a,c,e,d⟩ := chunk_tag i n len
      have tag : Tagged i (16*b+1) (tape i n ++ chunk i n) := by
        refine ⟨j,tape i n++a,c,by simp only [e,List.append_assoc],?_⟩
        rw [List.append_assoc,List.length_append,p,tape]; simpa [Nat.add_comm] using d
      exact h.add tag (by rw [List.length_append,tape_length,p] ; rw [p] at len; simp; omega)
    rw [List.append_assoc]
    exact ih (h.add (chunk_tag _ _ (by omega)) (by omega)) (by omega) (by omega)

theorem spaced (i : Bool) (pos : 0 < b) (n : ℕ) : Spaced i (16*b+1) (copies i b n) := by
  induction n with
  | zero =>
    refine ⟨Or.inl rfl,fun p r e => Or.inl ?_⟩
    change [] = p++r at e
    simp at e
    simp [e.2]
  | succ n ih =>
    rw [copies,List.replicate_succ,List.flatten_cons]
    exact ih.period b pos le_rfl

theorem find_run (pos : 0 < b) {n : ℕ} {p s q : Tape} (eq : copies i b n = p ++ s ++ q)
    (long : 2*(16*b+1) < s.length) :
    ∃ j : ℕ, ∃ a c : Tape, s = a ++ tagRun i false j ++ c := by
  rw [List.append_assoc] at eq
  rcases (spaced i pos n).2 _ _ eq with h|⟨j,a,c,e,d⟩
  · rw [List.length_append] at h; omega
  rcases List.append_eq_append_iff.mp e with ⟨w,f,_⟩|⟨w,f,_⟩
  · rw [f,List.length_append] at d; omega
  exact ⟨j,a,w,f⟩

end Engel.Cayley
