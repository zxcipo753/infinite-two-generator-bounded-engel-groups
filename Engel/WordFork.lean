module

public import Engel.PairStages

public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section

namespace Engel.Cayley
open FreeGroup

abbrev Letter := Bool × Bool
abbrev Tape := List Letter

theorem reverse_reduced {s : Tape} (a : IsReduced s) : IsReduced (invRev s) := by
  apply IsReduced.of_reduce_eq
  rw [reduce_invRev,a.reduce_eq]

theorem join_reduced {s t : Tape} {a b : Letter} (l : IsReduced (a::s))
    (r : IsReduced (b::t)) (ne : a ≠ b) : IsReduced (invRev (a::s) ++ (b::t)) := by
  have j : IsReduced (invRev [a] ++ (b::t)) := by
    change IsReduced ((a.1,!a.2)::b::t)
    refine isReduced_cons_cons.mpr ⟨?_,r⟩
    intro e
    exact Bool.not_eq.mpr (fun f => ne (Prod.ext e f))
  have i := reverse_reduced l
  rw [invRev_cons] at i ⊢
  exact i.append_overlap j (by simp [invRev])

theorem fork (s t : Tape) (l : IsReduced s) (r : IsReduced t) :
    ∃ p u v : Tape, s = p++u ∧ t = p++v ∧ IsReduced (invRev u ++ v) := by
  induction s generalizing t with
  | nil => exact ⟨[],[],t,rfl,rfl,r⟩
  | cons a s ih =>
    cases t with
    | nil => exact ⟨[],_,[],rfl,rfl,by rw [List.append_nil]; exact reverse_reduced l⟩
    | cons b t =>
      by_cases e : a = b
      · subst b
        obtain ⟨p,u,v,h,k,f⟩ := ih t (l.infix ⟨[a],[],by simp⟩) (r.infix ⟨[a],[],by simp⟩)
        exact ⟨a::p,u,v,by rw [h,List.cons_append],by rw [k,List.cons_append],f⟩
      exact ⟨[],_,_,rfl,rfl,join_reduced l r e⟩

def steps (x y : Words) := FreeGroup.norm (x⁻¹*y)

theorem steps_zero {x y : Words} : steps x y = 0 ↔ x = y := by
  rw [steps,FreeGroup.norm_eq_zero,inv_mul_eq_one]

theorem steps_symm (x y : Words) : steps x y = steps y x := by
  rw [steps,steps,← FreeGroup.norm_inv_eq (x := x⁻¹*y),mul_inv_rev,inv_inv]

theorem steps_tri (x y z : Words) : steps x z ≤ steps x y + steps y z := by
  simpa only [steps,inv_mul_cancel_left,mul_inv_cancel_left,mul_assoc]
    using norm_mul_le (x⁻¹*y) (y⁻¹*z)

theorem vertex_fork (o x y : Words) :
    ∃ p u v : Tape, (o⁻¹*x).toWord = p++u ∧ (o⁻¹*y).toWord = p++v ∧
      steps x y = u.length+v.length := by
  obtain ⟨p,u,v,l,r,h⟩ := fork (o⁻¹*x).toWord (o⁻¹*y).toWord isReduced_toWord isReduced_toWord
  refine ⟨p,u,v,l,r,?_⟩
  have i := congrArg mk l
  have j := congrArg mk r
  rw [mk_toWord,← mul_mk] at i j
  have k : x⁻¹*y = mk (invRev u ++ v) := by
    rw [show x⁻¹*y = (o⁻¹*x)⁻¹*(o⁻¹*y) by group,i,j,← mul_mk,← inv_mk]; group
  rw [steps,FreeGroup.norm,k,toWord_mk,h.reduce_eq,List.length_append,invRev_length]

theorem common_bound (o x y : Words) {p u v : Tape}
    (l : (o⁻¹*x).toWord = p++u) (r : (o⁻¹*y).toWord = p++v) :
    steps x y + 2*p.length ≤ steps o x + steps o y := by
  have i := congrArg mk l
  have j := congrArg mk r
  rw [mk_toWord,← mul_mk] at i j
  have k : x⁻¹*y = mk (invRev u ++ v) := by
    rw [show x⁻¹*y = (o⁻¹*x)⁻¹*(o⁻¹*y) by group,i,j,← mul_mk,← inv_mk]; group
  unfold steps
  rw [k]
  change _ ≤ (o⁻¹*x).toWord.length + (o⁻¹*y).toWord.length
  rw [l,r,List.length_append,List.length_append]
  have z := norm_mk_le (L₁ := invRev u ++ v)
  rw [List.length_append,invRev_length] at z
  omega

end Engel.Cayley
