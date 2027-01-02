module

public import Engel.TreeGeometry

@[expose] public section

namespace Engel.Cayley
open FreeGroup

open Filter

theorem repeat_length (s : Tape) (n : ℕ) :
    (List.replicate n s).flatten.length = n*s.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem norm_power_lower {g : Words} (ne : g ≠ 1) (n : ℕ) :
    n ≤ FreeGroup.norm (g^n) := by
  have nz : reduceCyclically g.toWord ≠ [] := by
    intro e
    have h := congrArg mk (reduceCyclically.conj_conjugator_reduceCyclically g.toWord)
    rw [e,List.append_nil,← mul_mk,← inv_mk,mul_inv_cancel,mk_toWord] at h
    exact ne h.symm
  have p := List.length_pos_iff.mpr nz
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [FreeGroup.norm,toWord_pow,reduceCyclically.reduce_flatten_replicate_succ
      isReduced_toWord,List.length_append,List.length_append,repeat_length]
    have := Nat.le_mul_of_pos_right (n+1) p
    omega

theorem tree_gap (g : Words) (t : ℝ) (h : tree.Stable g t) (pos : 0 < t) :
    10^31 < t := by
  have ne : g ≠ 1 := fun e => Stage.stable_infinite h pos
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨1,by decide,(pow_one g).trans e⟩)
  have bound : unit ≤ t := by
    apply ge_of_tendsto (h tree.base)
    filter_upwards [eventually_gt_atTop 0] with n hn
    change unit ≤ tree.disp (g^n) tree.base / n
    rw [tree_disp,span,steps,inv_one,one_mul,le_div_iff₀' (by positivity : (0:ℝ) < n)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast norm_power_lower ne n) unit_pos.le
  unfold unit at bound
  linarith

theorem cyclic_power {s : Tape} (h : IsCyclicallyReduced s) (n : ℕ) :
    ((mk s)^n).toWord = (List.replicate n s).flatten := by
  rw [pow_mk,toWord_mk,(h.flatten_replicate n).isReduced.reduce_eq]

theorem cyclic_span {s : Tape} (h : IsCyclicallyReduced s) (n : ℕ) :
    span 1 (mk s ^ n) = n * (s.length * unit) := by
  rw [span,steps,inv_one,one_mul,FreeGroup.norm,cyclic_power h,repeat_length,Nat.cast_mul,mul_assoc]

theorem cyclic_stable {s : Tape} (h : IsCyclicallyReduced s) : tree.Stable (mk s) (s.length*unit) := by
  obtain ⟨t,_,st⟩ := Stage.stable_exists (Y := tree) (mk s)
  suffices e : t = s.length*unit by rwa [← e]
  refine tendsto_nhds_unique (st tree.base) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  change s.length*unit = tree.disp (mk s ^ n) tree.base / n
  rw [tree_disp,cyclic_span h,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

end Engel.Cayley
