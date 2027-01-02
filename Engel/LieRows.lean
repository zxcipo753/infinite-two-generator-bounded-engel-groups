module

public import Engel.AdjointPower

@[expose] public section

namespace Engel.Graded
variable {B : Type} [Ring B] (a : Bool → B)

/-- Values of left-normed monomials of length n+1. -/
def row : ℕ → Set B
  | 0 => Set.range a
  | n+1 => {z | ∃ y ∈ row n, ∃ i, z = y*a i-a i*y}

theorem row_finite (n : ℕ) : (row a n).Finite := by
  induction n with
  | zero => exact Set.finite_range _
  | succ n ih =>
    have h := (ih.prod (Set.finite_univ (α := Bool))).image
      (fun t => t.1*a t.2-a t.2*t.1)
    apply h.subset
    rintro z ⟨y,hy,i,rfl⟩
    exact ⟨(y,i),⟨hy,Set.mem_univ _⟩,rfl⟩

def Stops : ℕ → B → Prop
  | 0,v => v = 0
  | n+1,v => ∀ i, Stops n (a i*v)

def Killed (V : Set B) (v : B) := ∀ s ∈ V, s*v = 0

def Test (V : Set B) := ∃ k, ∀ v : B, Killed V v → Stops a k v

def Stable (V : Set B) := ∀ s ∈ V, ∀ i, s*a i-a i*s ∈ V

variable {a} {V : Set B} {v : B}

theorem Killed.sub {w : B} (h : Killed V v) (g : Killed V w) : Killed V (v-w) :=
  fun s e => by rw [mul_sub,h s e,g s e,sub_self]

theorem Killed.swap {s : B} (h : Killed V v)
    (hs : ∀ i, s*a i-a i*s ∈ V) (i) : s*(a i*v) = a i*(s*v) := by
  have t := h _ (hs i)
  rw [sub_mul,mul_assoc,mul_assoc] at t
  exact sub_eq_zero.mp t

theorem Stable.letter (stable : Stable a V) (h : Killed V v) (i) : Killed V (a i*v) :=
  fun s hs => by rw [h.swap (stable s hs) i,h s hs,mul_zero]

theorem Stable.monomial (stable : Stable a V)
    {n : ℕ} {s : B} (hs : s ∈ row a n) (h : Killed V v) : Killed V (s*v) := by
  induction n generalizing s v with
  | zero =>
    obtain ⟨i,rfl⟩ := hs
    exact stable.letter h _
  | succ n ih =>
    obtain ⟨s,e,i,rfl⟩ := hs
    rw [sub_mul,mul_assoc,mul_assoc]
    exact (ih e (stable.letter h i)).sub (stable.letter (ih e h) i)

theorem Test.remove {s : B} {n p : ℕ} (t : Test a (insert s V))
    (stable : Stable a V) (hs : s ∈ row a n)
    (comm : ∀ i, s*a i-a i*s ∈ V) (power : s^p = 0) : Test a V := by
  obtain ⟨k,h⟩ := t
  have step (m : ℕ) (w : B) (hw : Killed V w) (stop : Stops a m (s*w)) :
      Stops a (k+m) w := by
    induction m generalizing w with
    | zero =>
      apply h
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact stop
      exact hw x hx
    | succ m ih =>
      rw [← Nat.add_assoc,Stops]
      intro i
      exact ih _ (stable.letter hw i) (by rw [hw.swap comm]; exact stop i)
  refine ⟨k*p,fun w hw => ?_⟩
  have z : s^p*w = 0 := by rw [power,zero_mul]
  clear power
  induction p generalizing w with
  | zero => simpa [Stops] using z
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    rw [pow_succ,mul_assoc] at z
    exact step _ _ hw (ih _ (stable.monomial hs hw) z)

end Engel.Graded
