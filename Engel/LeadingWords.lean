module

public import Engel.StandardPattern
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace Engel.Standard
open List
variable {α B : Type} [Ring B] (g : α → B)

def value (w : List α) := (w.map g).prod

theorem value_append (u v : List α) : value g (u ++ v) = value g u * value g v := by
  simp [value]

theorem value_single (a) : value g [a] = g a := by simp [value]

variable [LinearOrder α]

inductive Above (u : List α) : B → Prop
  | word (v : List α) (l : v.length = u.length) (t : u < v) : Above u (value g v)
  | zero : Above u 0
  | sub {a b} : Above u a → Above u b → Above u (a-b)

variable {g} {u v : List α} {a b : B}

theorem Above.add (h : Above g u a) (k : Above g u b) : Above g u (a+b) := by
  simpa using h.sub (Above.zero.sub k)

theorem Above.weaken (h : Above g u a) (e : v.length = u.length) (t : v < u) :
    Above g v a := by
  induction h with
  | word w l j => exact .word _ (l.trans e.symm) (t.trans j)
  | zero => exact .zero
  | sub _ _ x y => exact .sub x y

theorem Above.right (h : Above g u a) (v) : Above g (u ++ v) (a * value g v) := by
  induction h with
  | word w l j =>
    rw [← value_append]
    exact .word _ (by simp [l]) (append_strict j l.le _ _)
  | zero => rw [zero_mul]; exact .zero
  | sub _ _ x y => rw [sub_mul]; exact .sub x y

theorem Above.left (h : Above g v b) (u) : Above g (u ++ v) (value g u * b) := by
  induction h with
  | word w l j =>
    rw [← value_append]
    exact .word _ (by simp [l]) (extend_left j u)
  | zero => rw [mul_zero]; exact .zero
  | sub _ _ x y => rw [mul_sub]; exact .sub x y

theorem Above.mul (h : Above g u a) (k : Above g v b) : Above g (u ++ v) (a*b) := by
  induction h with
  | word w l j => exact (k.left w).weaken (by simp [l]) (append_strict j l.le _ _)
  | zero => rw [zero_mul]; exact .zero
  | sub _ _ x y => rw [sub_mul]; exact .sub x y

def Leads (g : α → B) (w : List α) (a : B) : Prop := Above g w (value g w - a)

theorem Leads.exact_value (g : α → B) (w) : Leads g w (value g w) := by
  unfold Leads
  rw [sub_self]
  exact .zero

theorem Leads.single (g : α → B) (i) : Leads g [i] (g i) :=
  value_single g i ▸ Leads.exact_value g [i]

theorem Leads.mul (x : Leads g u a) (y : Leads g v b) : Leads g (u ++ v) (a*b) := by
  unfold Leads at *
  have t := ((x.right v).add (y.left u)).sub (x.mul y)
  rw [value_append,show value g u * value g v - a*b =
    (value g u-a)*value g v + value g u*(value g v-b) - (value g u-a)*(value g v-b)
    by noncomm_ring]
  exact t

theorem Leads.bracket (x : Leads g u a) (y : Leads g v b) (t : u ++ v < v ++ u) :
    Leads g (u ++ v) (a*b-b*a) := by
  have e := x.mul y
  have f := y.mul x
  unfold Leads at *
  have r := (Above.word (g := g) _ (by simp [Nat.add_comm]) t).sub
    (f.weaken (by simp [Nat.add_comm]) t)
  rw [sub_sub_cancel] at r
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact e.add r

def essential (g : α → B) := {w | ¬ Above g w (value g w)}

theorem essential_closed (g : α → B) : Closed (essential g) := by
  rintro u v ⟨x,y,rfl⟩ h t
  apply h
  simp only [value_append,append_assoc]
  simpa only [append_assoc,value_append,mul_assoc] using ((t.left x).right y)

theorem essential_word [Finite α] {n} {w : List α} (l : w.length = n) (ne : value g w ≠ 0) :
    ∃ v ∈ essential g, v.length = n := by
  classical
  let T := {v : List α | v.length = n ∧ value g v ≠ 0}
  have ft : T.Finite := (finite_length_eq α n).subset (fun _ e => e.1)
  let F := ft.toFinset
  have m : F.Nonempty := ⟨w,ft.mem_toFinset.mpr ⟨l,ne⟩⟩
  let a := F.max' m
  have z : a ∈ T := ft.mem_toFinset.mp (F.max'_mem m)
  refine ⟨a,fun k => z.2 ?_,z.1⟩
  generalize value g a = c at *
  induction k with
  | zero => rfl
  | sub _ _ x y => rw [x,y,sub_self]
  | word v s t =>
    by_contra d
    exact t.not_ge (F.le_max' v (ft.mem_toFinset.mpr ⟨s.trans z.1,d⟩))

end Engel.Standard
