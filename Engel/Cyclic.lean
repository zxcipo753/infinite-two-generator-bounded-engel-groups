module

public import Engel.Centralizers

@[expose] public section

namespace Engel.NC
open Subgroup

def alt (b : Bool) : ℕ → List Bool
  | 0 => []
  | n+1 => b :: alt (!b) n

theorem alt_length (b : Bool) (n : ℕ) : (alt b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [alt,List.length_cons,ih]

theorem alt_even (b : Bool) (n : ℕ) :
    alt b (2*n+2) = alt b (2*n+1) ++ [!b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    simp only [alt,Bool.not_not,List.cons_append] at *
    exact congrArg (fun w => b :: (!b)::w) ih

variable (s : Size)

/-- Fully reduced syllable exponents are represented by naturals with
nonzero residue. Both possible initial factors are allowed. -/
def syllables (b : Bool) : List ℕ → U s
  | [] => 1
  | k::ks => gen s b ^ k * syllables (!b) ks

def trace (n : ℕ) (u : U s) : ZMod s.p :=
  coef s u (alt false n) + coef s u (alt true n)

theorem trace_step (n : ℕ) (h : 2*n+2 ≤ s.c) (b : Bool) (u : U s) :
    trace s (2*n+2) (gen s b * u) = trace s (2*n+2) (u * gen s b) := by
  have left (a : Bool) :
      coef s (gen s b * u) (alt a (2*n+2)) =
        coef s u (alt a (2*n+2)) + if a = b then coef s u (alt (!a) (2*n+1)) else 0 := by
    rw [alt]
    exact letter_left _ _ _ _ _ (by rw [alt_length]; omega)
  have right (a : Bool) :
      coef s (u * gen s b) (alt a (2*n+2)) =
        coef s u (alt a (2*n+2)) + if (!a) = b then coef s u (alt a (2*n+1)) else 0 := by
    rw [alt_even]
    exact letter_right _ _ _ _ _ (by rw [alt_length]; omega)
  unfold trace
  rw [left,left,right,right]
  cases b <;> simp <;> abel

theorem trace_cycle (n : ℕ) (h : 2*n+2 ≤ s.c) (u v : U s) :
    trace s (2*n+2) (u*v) = trace s (2*n+2) (v*u) := by
  suffices ∀ y, trace s (2*n+2) (u*y) = trace s (2*n+2) (y*u) from this v
  apply induction s _ _ _ u
  · intro y; rw [one_mul,mul_one]
  intro a x ih y
  rw [mul_assoc,trace_step s n h, mul_assoc,ih,mul_assoc]

theorem trace_conj (n : ℕ) (h : 2*n+2 ≤ s.c) (g u : U s) :
    trace s (2*n+2) (g*u*g⁻¹) = trace s (2*n+2) u := by
  rw [trace_cycle s n h,inv_mul_cancel_left]

theorem mismatch (b a : Bool) (w : List Bool) (hw : w.length < s.c) (ha : a ≠ b)
    (u : U s) (k : ℕ) :
    coef s (gen s b ^ k * u) (a::w) = coef s u (a::w) := by
  induction k with
  | zero => rw [pow_zero,one_mul]
  | succ k ih =>
    rw [pow_succ',mul_assoc,letter_left _ _ _ _ _ hw,ite_eq_right ha,add_zero,ih]

theorem head_term (b : Bool) (n : ℕ) (h : n < s.c) (u : U s) (k : ℕ) :
    coef s (gen s b ^ k * u) (alt b (n+1)) =
      coef s u (alt b (n+1)) + k * coef s u (alt (!b) n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have tail : coef s (gen s b ^ k * u) (alt (!b) n) = coef s u (alt (!b) n) := by
      cases n with
      | zero => rw [alt,constant,constant]
      | succ n => rw [alt]; exact mismatch _ _ _ _ (by rw [alt_length]; omega) (by simp) _ _
    rw [pow_succ',mul_assoc,alt,letter_left _ _ _ _ _ (by rw [alt_length]; omega),
      ite_eq_left rfl,tail,← alt.eq_2,ih,Nat.cast_succ,add_mul,one_mul,add_assoc]

theorem high (a b : Bool) (ks : List ℕ) (n : ℕ) (hn : ks.length < n) (h : n ≤ s.c) :
    coef s (syllables s b ks) (alt a n) = 0 := by
  induction ks generalizing a b n with
  | nil =>
    cases n with
    | zero => omega
    | succ n => rw [syllables,alt,identity]
  | cons k ks ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [syllables]
      by_cases he : a = b
      · subst a
        rw [head_term _ _ _ (by omega),ih _ _ _ (by omega) h,ih _ _ _ (by omega) (by omega),
          mul_zero,add_zero]
      rw [alt,mismatch _ _ _ _ (by rw [alt_length]; omega) he,← alt.eq_2]
      exact ih _ _ _ (by omega) h

theorem leading (b : Bool) (ks : List ℕ) (h : ks.length ≤ s.c) :
    coef s (syllables s b ks) (alt b ks.length) = (ks.prod : ZMod s.p) := by
  induction ks generalizing b with
  | nil => simp [alt,constant]
  | cons k ks ih =>
    rw [List.length_cons] at h
    rw [List.length_cons,syllables,head_term _ _ _ h,high _ _ _ _ _ (by omega) h,
      zero_add,ih _ (by omega),List.prod_cons,Nat.cast_mul]

theorem other (b : Bool) (ks : List ℕ) (hp : 0 < ks.length) (h : ks.length ≤ s.c) :
    coef s (syllables s b ks) (alt (!b) ks.length) = 0 := by
  cases ks with
  | nil => simp at hp
  | cons k ks =>
    rw [List.length_cons] at h
    rw [List.length_cons,syllables,alt,mismatch _ _ _ _ (by rw [alt_length]; omega) (by simp),
      ← alt.eq_2]
    exact high s _ _ _ _ (by omega) h

theorem trace_value (b : Bool) (ks : List ℕ) (hp : 0 < ks.length) (h : ks.length ≤ s.c) :
    trace s ks.length (syllables s b ks) = (ks.prod : ZMod s.p) := by
  have e := other s b ks hp h
  unfold trace
  cases b <;> simp only [Bool.not_false,Bool.not_true] at e
  · rw [leading s _ _ h,e,add_zero]
  · rw [leading s _ _ h,e,zero_add]

theorem axis_zero (n : ℕ) (h : 2*n+2 ≤ s.c) (g : U s) (b : Bool)
    {u : U s} (hu : u ∈ zpowers (g * gen s b * g⁻¹)) : trace s (2*n+2) u = 0 := by
  obtain ⟨k,rfl⟩ := nat_power s hu
  change trace s _ (((MulAut.conj g) (gen s b)) ^ k) = 0
  rw [← map_pow,MulAut.conj_apply,trace_conj s n h]
  have e : gen s b ^ k = syllables s b [k] := by simp [syllables]
  rw [e,trace,high _ _ _ _ _ (by simp) h,high _ _ _ _ _ (by simp) h,add_zero]

/-- Cyclically reduced words in the free product of two cyclic groups
alternate with an even syllable count. No coordinate conjugate contains
the image of any such word in the specified length interval. -/
theorem separation (b : Bool) (ks : List ℕ) (low : 2 ≤ ks.length) (high' : ks.length ≤ s.c)
    (parity : Even ks.length) (reduced : ∀ k ∈ ks, ¬ s.p ∣ k)
    (g : U s) (a : Bool) :
    syllables s b ks ∉ zpowers (g * gen s a * g⁻¹) := by
  intro hu
  obtain ⟨n,hn⟩ : ∃ n, ks.length = 2*n+2 := by
    obtain ⟨i,hi⟩ := parity
    exact ⟨i-1,by omega⟩
  have he := axis_zero s n (by omega) g a hu
  rw [← hn,trace_value _ _ _ (by omega) high'] at he
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
  have aux (l : List ℕ) (hr : ∀ k ∈ l, ¬ s.p ∣ k) : ¬ s.p ∣ l.prod := by
    induction l with
    | nil => exact s.prime.not_dvd_one
    | cons k l ih =>
      rw [List.prod_cons,s.prime.dvd_mul]
      exact not_or.mpr ⟨hr k (by simp),ih (fun x hx => hr x (by simp [hx]))⟩
  exact aux ks reduced hd

end Engel.NC
