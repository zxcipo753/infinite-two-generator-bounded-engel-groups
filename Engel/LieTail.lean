module

public import Engel.LieRows

@[expose] public section

namespace Engel.Graded
variable {B : Type} [Ring B] (a : Bool → B)

def higher (n : ℕ) : Set B := {s | ∃ m, n ≤ m ∧ s ∈ row a m}

theorem next_row {s : B} {n} (hs : s ∈ row a n) (i) : s*a i-a i*s ∈ higher a (n+1) :=
  ⟨n+1,le_rfl,s,hs,i,rfl⟩

theorem higher_test {p : ℕ} (pow : ∀ n, ∀ s ∈ row a n, s^p = 0) (n : ℕ) :
    Test a (higher a n) := by
  induction n with
  | zero =>
    refine ⟨1,fun v h => ?_⟩
    rw [Stops]
    exact fun i => h (a i) ⟨0,le_rfl,i,rfl⟩
  | succ n ih =>
    have remove (S : Set B) (fin : S.Finite) (le : S ⊆ row a n)
        (input : Test a (S ∪ higher a (n+1))) : Test a (higher a (n+1)) := by
      induction S,fin using Set.Finite.induction_on with
      | empty => simpa using input
      | @insert s U _ _ rec =>
        obtain ⟨hs,hU⟩ := Set.insert_subset_iff.mp le
        rw [Set.insert_union] at input
        apply rec hU
        refine input.remove ?_ hs (fun i => Or.inr (next_row _ hs i)) (pow n s hs)
        intro w hw i
        apply Or.inr
        rcases hw with h|⟨m,ge,e⟩
        · exact next_row _ (hU h) i
        exact ⟨m+1,by omega,w,e,i,rfl⟩
    apply remove _ (row_finite a n) (Set.Subset.refl _)
    have eq : row a n ∪ higher a (n+1) = higher a n := by
      ext s
      constructor
      · rintro (h|⟨m,e,h⟩)
        · exact ⟨n,le_rfl,h⟩
        exact ⟨m,by omega,h⟩
      rintro ⟨m,e,h⟩
      rcases e.eq_or_lt with rfl|lt
      · exact Or.inl h
      exact Or.inr ⟨m,lt,h⟩
    rwa [eq]

theorem associative_bound {p : ℕ} (pow : ∀ n, ∀ s ∈ row a n, s^p = 0)
    (nil : ∃ n, ∀ s ∈ row a n, s = 0) : ∃ k, Stops a k 1 := by
  obtain ⟨n,hn⟩ := nil
  obtain ⟨k,hk⟩ := higher_test a pow n
  refine ⟨k,hk _ ?_⟩
  rintro s ⟨m,le,h⟩
  rw [mul_one]
  induction m,le using Nat.le_induction generalizing s with
  | base => exact hn _ h
  | succ m _ ih =>
    obtain ⟨s,e,i,rfl⟩ := h
    rw [ih s e,zero_mul,mul_zero,sub_self]

theorem System.row_atoms {G A : Type} [Group G] [Ring A]
    (S : System G A B) (atoms : ∀ i, a i ∈ S.atoms) (n) :
    row a n ⊆ S.atoms := by
  induction n with
  | zero => rintro _ ⟨i,rfl⟩; exact atoms i
  | succ n ih =>
    rintro _ ⟨s,e,i,rfl⟩
    exact S.bracket (ih e) (atoms i)

end Engel.Graded
