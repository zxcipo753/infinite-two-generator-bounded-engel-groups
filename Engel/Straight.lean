module

public import Engel.Shifts
public import Mathlib.Topology.Algebra.ConstMulAction

@[expose] public section

/-! Detecting an unbounded broken orbit without an axis theorem.
If doubling never gains more than four hyperbolicity constants, the
midpoint of a longest orbit chord is moved a bounded distance by an
arbitrarily long initial list of powers. -/
namespace Engel.Stage

def CompactCover (Y : Stage) : Prop :=
  ∃ K : Set Y.X, IsCompact K ∧ ∀ x : Y.X, ∃ h : Y.G, h • x ∈ K

variable {Y : Stage} {D : ℝ} {g : Y.G}

theorem finite_movers [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (x : Y.X) (R : ℝ) : {a : Y.G | Y.disp a x ≤ R}.Finite := by
  have fin := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Y.G)
    (isCompact_singleton (x := x)) (isCompact_closedBall x R)
  apply fin.subset
  intro a ha
  exact ⟨a • x,⟨x,rfl,rfl⟩,Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le ha)⟩

theorem uniform_movers [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (R : ℝ) :
    ∃ N : ℕ, ∀ x : Y.X, ∀ a : Fin (N+1) → Y.G,
      (∀ i, Y.disp (a i) x ≤ R) → ¬ Function.Injective a := by
  obtain ⟨K,hK,h⟩ := cover
  obtain ⟨b,hb⟩ := hK.isBounded.subset_closedBall Y.base
  let S := {a : Y.G | Y.disp a Y.base ≤ 2*b+R}
  have : Finite S := (finite_movers Y.base (2*b+R)).to_subtype
  refine ⟨Nat.card S,fun x a ha inj => ?_⟩
  obtain ⟨u,hu⟩ := h x
  have e := Metric.mem_closedBall.mp (hb hu)
  have small (i) : MulAut.conj u (a i) ∈ S := by
    let t := MulAut.conj u (a i)
    have s : dist (u • x) (t • u • x) ≤ R := by
      unfold t
      rw [MulAut.conj_apply,mul_smul,mul_smul,inv_smul_smul,Y.iso]
      exact ha i
    change dist Y.base (t • Y.base) ≤ _
    linarith [dist_triangle Y.base (u • x) (t • Y.base),dist_comm (u • x) Y.base,
      dist_triangle (u • x) (t • u • x) (t • Y.base),Y.iso t (u • x) Y.base]
  have hh := Nat.card_le_card_of_injective (fun i => (⟨_,small i⟩ : S))
    (fun _ _ he => inj ((MulAut.conj u).injective (congrArg Subtype.val he)))
  rw [Nat.card_fin] at hh
  exact (Nat.not_succ_le_self _) hh

theorem midpoint_bound (hyp : Hyperbolic Y.X D) {x y z w : Y.X} {r : ℝ}
    (hx : dist x z = dist x y / 2) (hy : dist y z = dist x y / 2)
    (a : dist x w ≤ r) (b : dist y w ≤ r) : dist z w ≤ r - dist x y / 2 + 2*D := by
  have e := hyp x y w z
  rcases le_total (gp x w z) (gp y w z) with k|k
  · rw [min_eq_left k] at e
    unfold gp at e
    linarith [dist_comm z x,dist_comm z y]
  rw [min_eq_right k] at e
  unfold gp at e
  linarith [dist_comm z x,dist_comm z y]

theorem midpoint_move (hyp : Hyperbolic Y.X D) {x y z : Y.X} {r : ℝ}
    (hx : dist x z = dist x y / 2) (hy : dist y z = dist x y / 2)
    (a : dist x (g • x) ≤ dist x y + r) (b : dist y (g • y) ≤ dist x y + r)
    (c : dist x (g • y) ≤ dist x y + r) (d : dist y (g • x) ≤ dist x y + r) :
    Y.disp g z ≤ r + 4*D := by
  have hx' := midpoint_bound hyp hx hy a d
  have hy' := midpoint_bound hyp hx hy c b
  have k := midpoint_bound hyp (x := g • x) (y := g • y) (z := g • z)
    (by rw [Y.iso,Y.iso,hx]) (by rw [Y.iso,Y.iso,hy])
    ((dist_comm _ _).trans_le hx') ((dist_comm _ _).trans_le hy')
  rw [Y.iso,dist_comm (g • z) z] at k
  unfold disp
  linarith

theorem gain [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (inf : ¬IsOfFinOrder g) (x : Y.X) :
    ∃ n : ℕ, 0 < n ∧ Y.disp (g^n) x + 4*D < Y.disp (g^(n+n)) x := by
  by_contra! bad
  let f : ℕ → ℝ := fun i => Y.disp (g^i) x
  have nn : 0 ≤ Y.disp g x := dist_nonneg
  obtain ⟨N,cap⟩ := uniform_movers cover (Y.disp g x + 8*D)
  obtain ⟨n,hn,maxi⟩ := (Finset.range (N+1)).exists_max_image f (by simp)
  have nle : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have ub (j : ℕ) (hj : j ≤ N) : f j ≤ f n := maxi j (Finset.mem_range.mpr (by omega))
  have longer (j : ℕ) (hj : j ≤ N+N) : f j ≤ f n + (Y.disp g x + 4*D) := by
    let l := j / 2
    have hl : l ≤ N := by unfold l; omega
    have e : f (l+l) ≤ f n + 4*D := by
      by_cases h : l = 0
      · rw [h,Nat.zero_add]; linarith [ub 0 (by omega)]
      exact (bad l (by omega)).trans (add_le_add_left (ub l hl) _)
    rcases (show j = l+l ∨ j = l+l+1 by unfold l; omega) with u|u
    · rw [u]; linarith
    rw [u]
    unfold f at *
    rw [pow_succ]
    linarith [Y.disp_mul (g^(l+l)) g x]
  let y := g^n • x
  have de : dist x y = f n := rfl
  have hnn : 0 ≤ dist x y := dist_nonneg
  obtain ⟨z,_,hx,hy⟩ := seg x y (dist x y / 2) (by linarith) (by linarith)
  have hy' : dist y z = dist x y / 2 := by rw [dist_comm,hy]; ring
  apply cap z (fun i => g^i.val) _ (fun i j he =>
    Fin.ext (injective_pow_iff_not_isOfFinOrder.mpr inf he))
  intro i
  have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
  have a : dist x (g^i.val • x) ≤ dist x y + (Y.disp g x + 4*D) := by
    rw [de]
    exact longer _ (by omega)
  have b : dist y (g^i.val • y) ≤ dist x y + (Y.disp g x + 4*D) := by
    unfold y
    rw [← mul_smul,← pow_add,add_comm i.val n,pow_add,mul_smul,Y.iso]
    exact a
  have c : dist x (g^i.val • y) ≤ dist x y + (Y.disp g x + 4*D) := by
    rw [de]
    unfold y
    rw [← mul_smul,← pow_add]
    exact longer _ (by omega)
  have d : dist y (g^i.val • x) ≤ dist x y + (Y.disp g x + 4*D) := by
    rw [de]
    unfold y
    rcases le_total n i.val with h|h
    · conv_lhs => rhs; rw [← Nat.add_sub_of_le h,pow_add,mul_smul]
      rw [Y.iso]
      exact longer _ (by omega)
    conv_lhs => lhs; rw [← Nat.add_sub_of_le h,pow_add,mul_smul]
    rw [Y.iso,dist_comm]
    exact longer _ (by omega)
  change Y.disp (g^i.val) z ≤ _
  linarith [midpoint_move hyp hx hy' a b c d]

end Engel.Stage
