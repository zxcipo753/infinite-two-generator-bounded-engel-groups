module

public import Engel.WordFork

@[expose] public section

namespace Engel.Cayley
open FreeGroup

theorem steps_branch (o x y : Words) :
    ∃ n, (o⁻¹*x).toWord.take n = (o⁻¹*y).toWord.take n ∧ n ≤ steps o x ∧ n ≤ steps o y ∧
      steps x y + 2*n = steps o x + steps o y := by
  obtain ⟨p,u,v,l,r,d⟩ := vertex_fork o x y
  refine ⟨p.length,?_,?_⟩
  · rw [l,r,List.take_left,List.take_left]
  rw [d]
  change _ ≤ (o⁻¹*x).toWord.length ∧ _ ≤ (o⁻¹*y).toWord.length ∧
    _ = (o⁻¹*x).toWord.length + (o⁻¹*y).toWord.length
  rw [l,r,List.length_append,List.length_append]
  omega

theorem steps_four (o x y z : Words) :
    steps x y + steps o z ≤ max (steps x z + steps o y) (steps y z + steps o x) := by
  obtain ⟨n,h,l,_,j⟩ := steps_branch o x z
  obtain ⟨m,k,_,_,i⟩ := steps_branch o y z
  let r := min n m
  have f := congrArg (List.take r) h
  have g := congrArg (List.take r) k
  have hn : r ≤ n := min_le_left _ _
  have hm : r ≤ m := min_le_right _ _
  simp only [List.take_take,min_eq_left hn,min_eq_left hm] at f g
  have a := (List.take_append_drop r (o⁻¹*x).toWord).symm
  have b := (List.take_append_drop r (o⁻¹*y).toWord).symm
  rw [← f.trans g.symm] at b
  have c := common_bound o x y a b
  rw [List.length_take,min_eq_left (show r ≤ (o⁻¹*x).toWord.length from hn.trans l)] at c
  unfold r at c
  omega

noncomputable def unit : ℝ := 2*10^31
noncomputable def span (x y : Words) : ℝ := steps x y * unit

theorem unit_pos : 0 < unit := by unfold unit; norm_num

theorem span_nn (x y : Words) : 0 ≤ span x y :=
  mul_nonneg (Nat.cast_nonneg _) unit_pos.le

theorem span_zero {x y : Words} : span x y = 0 ↔ x = y := by
  simp [span,unit_pos.ne',steps_zero]

theorem span_self (x : Words) : span x x = 0 := span_zero.mpr rfl

theorem span_comm (x y : Words) : span x y = span y x := by rw [span,steps_symm]; rfl

theorem span_tri (x y z : Words) : span x z ≤ span x y + span y z := by
  unfold span
  rw [← add_mul,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast steps_tri x y z) unit_pos.le

theorem span_four (x y z w : Words) :
    span x y + span z w ≤ max (span x z + span y w) (span x w + span z y) := by
  have k := steps_four w x y z
  rw [steps_symm w z,steps_symm w y,steps_symm w x,steps_symm y z,add_comm (steps z y)] at k
  unfold span
  rw [← add_mul,← add_mul,← add_mul,← max_mul_of_nonneg _ _ unit_pos.le]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) unit_pos.le

theorem span_mul (g x y : Words) : span (g*x) (g*y) = span x y := by
  unfold span steps
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

end Engel.Cayley
