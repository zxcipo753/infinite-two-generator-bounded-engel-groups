module

public import Engel.TreeLengths

@[expose] public section

namespace Engel.Cayley
open FreeGroup

def stripe (i a b : Bool) (n : ℕ) : Tape := (i,a) :: List.replicate n (!i,b)

def first (i : Bool) (j : ℕ) : Tape :=
  stripe i true true (4*j+1) ++ stripe i false false (4*j+2)

def chunk (i : Bool) (j : ℕ) : Tape :=
  first i j ++ stripe i true false (4*j+3) ++ stripe i false true (4*j+4)

def tape (i : Bool) : ℕ → Tape
  | 0 => [(i,true)]
  | j+1 => tape i j ++ chunk i j

def copies (i : Bool) (b n : ℕ) : Tape := (List.replicate n (tape i b)).flatten

def tagRun (i s : Bool) (j : ℕ) : Tape := stripe i true s (4*j+3) ++ [(i,false)]

theorem stripe_value (i a b : Bool) (n : ℕ) :
    mk (stripe i a b n) =
      (if a then of i else (of i)⁻¹) * (if b then (of (!i))^n else ((of (!i))^n)⁻¹) := by
  have j (x : Letter) : mk (List.replicate n x) = (mk [x])^n := by
    rw [pow_mk]; congr 1
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,ih]; rfl
  rw [stripe,show ∀ (x : Letter) l, mk (x::l) = mk [x] * mk l from fun _ _ => rfl,j]
  cases a <;> cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false,← inv_pow] <;> rfl

theorem tape_value (i : Bool) (b : ℕ) : mk (tape i b) = initial i b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [tape,← mul_mk,ih,initial,chunk,first,← mul_mk,← mul_mk,← mul_mk]
    simp only [stripe_value,Bool.false_eq_true,ite_true,ite_false,block,mul_assoc]

theorem chunk_length (i : Bool) (j : ℕ) : (chunk i j).length = 16*j+14 := by
  simp only [chunk,first,stripe,List.length_append,List.length_cons,List.length_replicate]
  omega

theorem tape_length (i : Bool) (b : ℕ) : (tape i b).length = 8*b^2+6*b+1 := by
  induction b with
  | zero => simp [tape]
  | succ b ih => rw [tape,List.length_append,chunk_length,ih]; ring

theorem stripe_append {t : Tape} {i a b : Bool} {n : ℕ} (h : IsReduced t)
    (last : ∀ x ∈ t.getLast?, x.1 = i → x.2 = a) :
    IsReduced (t ++ stripe i a b (n+1)) ∧
      (t ++ stripe i a b (n+1)).getLast? = some (!i,b) := by
  have rep : IsReduced (List.replicate (n+1) (!i,b)) :=
    IsReduced.of_reduce_eq (reduce_replicate _ _)
  have s : IsReduced (stripe i a b (n+1)) := by
    change IsReduced ([(i,a)] ++ List.replicate (n+1) (!i,b))
    apply List.IsChain.append IsReduced.singleton rep
    simp [List.head?_replicate]
  constructor
  · apply List.IsChain.append h s
    simp only [stripe,List.head?_cons,Option.mem_def,Option.some.injEq]
    rintro x hx y rfl
    exact last x hx
  rw [stripe,List.replicate_succ',← List.cons_append,← List.append_assoc,List.getLast?_concat]

theorem tape_shape (i : Bool) (b : ℕ) :
    IsReduced (tape i b) ∧ (tape i b).head? = some (i,true) ∧
    ∀ x ∈ (tape i b).getLast?, x.1 = i → x.2 = true := by
  induction b with
  | zero => exact ⟨IsReduced.singleton,rfl,by simp [tape]⟩
  | succ j ih =>
    obtain ⟨a,e⟩ := stripe_append (n := 4*j) (b := true) ih.1 ih.2.2
    obtain ⟨c,f⟩ := stripe_append (n := 4*j+1) (i := i) (a := false) (b := false)
      a (by rw [e]; simp)
    obtain ⟨d,g⟩ := stripe_append (n := 4*j+2) (i := i) (a := true) (b := false)
      c (by rw [f]; simp)
    obtain ⟨k,m⟩ := stripe_append (n := 4*j+3) (i := i) (a := false) (b := true)
      d (by rw [g]; simp)
    have eq : tape i (j+1) = (((tape i j ++ stripe i true true (4*j+1)) ++
        stripe i false false (4*j+2)) ++ stripe i true false (4*j+3)) ++
        stripe i false true (4*j+4) := by simp only [tape,chunk,first,List.append_assoc]
    refine ⟨eq.symm ▸ k,by simp [tape,List.head?_append,ih.2.1],?_⟩
    rw [eq,m]; simp

theorem tape_cyclic (i : Bool) (b : ℕ) : IsCyclicallyReduced (tape i b) := by
  obtain ⟨h,j,k⟩ := tape_shape i b
  refine ⟨h,?_⟩
  rw [j]
  simpa using k

theorem copies_value (i : Bool) (b n : ℕ) :
    (initial i b ^ n).toWord = copies i b n := by
  rw [← tape_value,cyclic_power (tape_cyclic i b)]; rfl

end Engel.Cayley
