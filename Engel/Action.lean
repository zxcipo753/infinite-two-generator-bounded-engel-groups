module

public import Engel.Basic
public import Engel.Paths
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

@[expose] public section

/-! The induction of Section 11. The input separates the estimates used
in a single space from the assertions about two consecutive spaces. -/
namespace Engel
open Subgroup

structure Scales where
  c : ℕ
  m : ℕ
  R : ℕ
  s : ℝ
  ell : ℝ
  U : ℝ
  pos : 0 < s
  gap : 3*s < ell
  upper : ell ≤ U
  growth_cap : U < (3/2:ℝ)^R * s
  count : 0 < R

def Scales.n (d : Scales) := 10*d.R + d.m + d.c + 5

structure Stage where
  G : Type
  grp : Group G
  X : Type
  metric : MetricSpace X
  act : MulAction G X
  iso : ∀ (a : G) (x y : X), dist (a • x) (a • y) = dist x y
  base : X

attribute [instance] Stage.grp Stage.metric Stage.act

namespace Stage
variable (Y : Stage)

noncomputable def disp (a : Y.G) (x : Y.X) := dist x (a • x)

noncomputable def energy (a b : Y.G) :=
  sInf (Set.range fun x : Y.X => max (Y.disp a x) (Y.disp b x))

theorem energy_le (a b : Y.G) (x : Y.X) : Y.energy a b ≤ max (Y.disp a x) (Y.disp b x) := by
  unfold energy
  refine csInf_le ?_ ⟨x,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨y,rfl⟩
  exact le_max_of_le_left dist_nonneg

theorem disp_mul (a b : Y.G) (x : Y.X) : Y.disp (a*b) x ≤ Y.disp a x + Y.disp b x := by
  unfold disp
  rw [mul_smul]
  exact (dist_triangle x (a • x) (a • b • x)).trans (by rw [Y.iso])

theorem disp_inv (a : Y.G) (x : Y.X) : Y.disp a⁻¹ x = Y.disp a x := by
  unfold disp
  rw [← Y.iso a x (a⁻¹ • x), smul_inv_smul, dist_comm]

theorem triple (a b : Y.G) : Y.energy a (b*a*b⁻¹) ≤ 3 * Y.energy a b := by
  suffices h : Y.energy a (b*a*b⁻¹) / 3 ≤ Y.energy a b by linarith
  apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨Y.base⟩)
  rintro _ ⟨x,rfl⟩
  have h := Y.disp_mul (b*a) b⁻¹ x
  rw [Y.disp_inv] at h
  have h₁ := le_max_left (Y.disp a x) (Y.disp b x)
  have h₂ := le_max_right (Y.disp a x) (Y.disp b x)
  have h₃ : 0 ≤ Y.disp a x := dist_nonneg
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr
  apply (Y.energy_le a _ x).trans
  exact max_le (by linarith) (by linarith [Y.disp_mul b a x])

def elementary (a b : Y.G) : Prop :=
  Group.IsVirtuallyCyclic (closure ({a,b} : Set Y.G))

theorem elementary_word (a b : Y.G) {c : ℕ}
    (h : (⊤ : Subgroup (closure ({a,b} : Set Y.G))).lowerCentralSeries c = ⊥) :
    W a b c = a := by
  simpa only [zero_add,MonoidHom.id_apply] using pair_filling (m := 0) a b (MonoidHom.id _) (closure {a,b})
    (subset_closure (Set.mem_insert _ _)) (subset_closure (Set.mem_insert_of_mem _ rfl)) h

theorem conj_W (a h : Y.G) (hc : IsConj a h) (i : ℕ) : IsConj a (W a h i) := by
  cases i with
  | zero => exact hc
  | succ i => exact isConj_iff.mpr ⟨_,rfl⟩

end Stage
end Engel
