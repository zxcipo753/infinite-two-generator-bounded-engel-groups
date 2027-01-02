module

public import Engel.OrbitChord
public import Engel.Commensuration

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y : Stage} {D q : ℝ} {g h : Y.G} {x : Y.X}

theorem power_far [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (inf : ¬IsOfFinOrder g) (x : Y.X) (R : ℝ) (i : ℤ) (hi : i ≠ 0) :
    ∃ n : ℤ, R < Y.disp (g^(i*n)) x := by
  by_contra! small
  have := (finite_movers x R).to_subtype
  let f : ℤ → {a : Y.G | Y.disp a x ≤ R} := fun n => ⟨_,small n⟩
  have inj : Function.Injective f := fun _ _ e =>
    mul_left_cancel₀ hi (injective_zpow_iff_not_isOfFinOrder.mpr inf (congrArg Subtype.val e))
  exact (inferInstance : Infinite ℤ).not_finite (Finite.of_injective f inj)

theorem positive_target (n : ℤ) :
    ∀ i j : ℤ, MulAut.conj h (g^i) = g^j →
      ∃ k : ℤ, MulAut.conj h (g^k) = g^(j*n).natAbs := by
  intro i j e
  have a : MulAut.conj h (g^(i*n)) = g^(j*n) := by rw [zpow_mul,map_zpow,e,zpow_mul]
  rw [← zpow_natCast]
  rcases le_total 0 (j*n) with l|l
  · exact ⟨i*n,by rw [Int.natAbs_of_nonneg l,a]⟩
  refine ⟨-(i*n),?_⟩
  rw [← Int.natAbs_neg,Int.natAbs_of_nonneg (neg_nonneg.mpr l),zpow_neg,zpow_neg,map_inv,a]

theorem StraightAt.near_power [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (s : Y.StraightAt g x D q) (inf : ¬IsOfFinOrder g) (mem : h ∈ powerGroup g) :
    ∃ l : ℤ, dist (g^l • x) (h • x) ≤ Y.disp g x + 2*(q+4*D) + 2*D := by
  obtain ⟨i,j,_,hj,e⟩ := mem
  let b := Y.disp h x
  obtain ⟨n,hn⟩ := power_far inf x (3*b + 2*(q+2*D) + 4*D) j hj
  let k := (j*n).natAbs
  obtain ⟨m,hm⟩ := positive_target (g := g) (h := h) n i j e
  have large : 3*b + 2*(q+2*D) + 4*D < Y.disp (g^k) x := by
    change _ < Y.disp (g^(j*n).natAbs) x
    rw [← zpow_natCast]
    rcases le_total 0 (j*n) with l|l
    · rwa [Int.natAbs_of_nonneg l]
    rwa [← Int.natAbs_neg,Int.natAbs_of_nonneg (neg_nonneg.mpr l),zpow_neg,Y.disp_inv]
  have link (a t : Y.G) (r : MulAut.conj h a = t) :
      dist (h • a • x) (t • x) = b := by
    have eq : h • a • x = t • h • x := by
      rw [← r,MulAut.conj_apply,mul_smul,mul_smul,inv_smul_smul]
    rw [eq,Y.iso,dist_comm]
    rfl
  have near := link _ _ hm
  have near' := link _ _ (show MulAut.conj h ((g^m)⁻¹) = (g^k)⁻¹ by rw [map_inv,hm])
  have ang : gp ((g^k)⁻¹ • x) (g^k • x) (h • x) ≤ q+4*D := by
    have p := s.signed_ends m
    rw [← gp_iso h] at p
    have far : b + 2*(q+2*D) + 4*D < dist (h • x) (h • g^m • x) := by
      change 3*dist x (h • x) + 2*(q+2*D) + 4*D < dist x (g^k • x) at large
      change dist (h • g^m • x) (g^k • x) = dist x (h • x) at near
      unfold b disp
      linarith [dist_triangle x (h • x) (g^k • x),
        dist_triangle (h • x) (h • g^m • x) (g^k • x)]
    have far' : b + 2*(q+2*D) + 4*D < dist (h • x) (h • (g^m)⁻¹ • x) := by
      rw [Y.iso] at far ⊢
      exact far.trans_eq (Y.disp_inv _ _).symm
    linarith [change_ends s.hyp s.positive p near'.le near.le far' far]
  apply s.chord_cover k _ ang
  have p := s.ends k
  unfold gp at p
  change (Y.disp (g^k)⁻¹ x + Y.disp (g^k) x - _) / _ ≤ _ at p
  rw [Y.disp_inv] at p
  have a : dist ((g^k)⁻¹ • x) (h • x) ≤ Y.disp (g^k) x + b := by
    rw [← Y.disp_inv (g^k) x]
    unfold b disp
    linarith [dist_triangle ((g^k)⁻¹ • x) x (h • x),dist_comm x ((g^k)⁻¹ • x)]
  have nn : 0 ≤ b := dist_nonneg
  linarith [s.positive]

end Engel.Stage
