module

public import Engel.SelectedKernels

@[expose] public section

namespace Engel.Cone
open Metric
variable {X Z : Type} [MetricSpace X] [MetricSpace Z] {D L r : ℝ} {C : Set X}
  (φ : X ≃ Z) (hl : 0 < L) (scale : ∀ x y, dist x y = L * dist (φ x) (φ y))

include hl scale

theorem scale_inf (ne : C.Nonempty) (x : X) :
    infDist x C = L * infDist (φ x) (φ '' C) := by
  apply le_antisymm
  · rw [← div_le_iff₀' hl]
    apply (le_infDist (ne.image φ)).mpr
    rintro _ ⟨y,m,rfl⟩
    rw [div_le_iff₀' hl,← scale]
    exact infDist_le_dist_of_mem m
  apply (le_infDist ne).mpr
  intro y hy
  rw [scale]
  exact mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem (Set.mem_image_of_mem _ hy)) hl.le

theorem scale_collar (ne : C.Nonempty) (r : ℝ) :
    φ '' collar C r = collar (φ '' C) (r/L) := by
  ext z
  obtain ⟨x,rfl⟩ := φ.surjective z
  rw [Set.mem_image_iff_of_inverse (f := ⇑φ) (g := ⇑φ.symm) φ.symm_apply_apply φ.apply_symm_apply,φ.symm_apply_apply]
  change infDist x C ≤ r ↔ infDist (φ x) (φ '' C) ≤ r/L
  rw [scale_inf φ hl scale ne,le_div_iff₀' hl]

theorem Travel.rescale {x y : X} {a : ℝ} (t : Travel C x y a) :
    Travel (φ '' C) (φ x) (φ y) (a/L) := by
  obtain ⟨pos,f,rfl,rfl,mem,speed⟩ := t
  have stop := mul_div_cancel₀ a hl.ne'
  refine ⟨div_nonneg pos hl.le,fun s => φ (f (L*s)),by simp only [mul_zero],by simp only [stop],?_,?_⟩
  · intro s hs hi
    exact Set.mem_image_of_mem φ (mem _ (mul_nonneg hl.le hs) ((le_div_iff₀' hl).mp hi))
  intro s t hs st hi
  apply le_of_mul_le_mul_left _ hl
  rw [← scale,mul_sub]
  exact speed _ _ (mul_nonneg hl.le hs) (mul_le_mul_of_nonneg_left st hl.le)
    ((le_div_iff₀' hl).mp hi)

theorem Strong.rescale (h : Strong D C) : Strong (D/L) (φ '' C) := by
  refine ⟨h.nonempty.image _,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨a,t⟩ := h.paths _ hx _ hy
    exact ⟨_,t.rescale φ hl scale⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply le_of_mul_le_mul_left _ hl
    have e : L*intrinsic (φ '' C) (φ x) (φ y) ≤ intrinsic C x y := by
      apply h.le hx hy
      intro a t
      exact (le_div_iff₀' hl).mp (t.rescale φ hl scale).upper
    rw [mul_add,← scale,mul_left_comm L,mul_div_cancel₀ _ hl.ne']
    exact e.trans (h.bound _ hx _ hy)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ z
  obtain ⟨w,rfl⟩ := φ.surjective z
  apply le_of_mul_le_mul_left _ hl
  rw [← scale_inf φ hl scale h.nonempty,mul_add,mul_left_comm L 2,mul_div_cancel₀ _ hl.ne']
  have e := h.qc _ hx _ hy w
  rw [gp,scale w x,scale w y,scale x y] at e
  unfold gp
  linarith

end Engel.Cone

namespace Engel.Bounds
open Real
set_option exponentiation.threshold 4096

theorem cancellation_margins (u : ℕ) :
    (10:ℝ)^8/(invEps u:ℝ) ≤ 1/10^1000 ∧
    2000*Stage.padded u/(invEps u:ℝ) ≤ 1/10^1000 := by
  have pos : (0:ℝ) < invEps u := lt_of_lt_of_le (by norm_num) (width u)
  have one : (1:ℝ) ≤ L u := by exact_mod_cast (length_pos u)
  rw [div_le_div_iff₀ pos (by positivity),div_le_div_iff₀ pos (by positivity)]
  rw [Stage.padded_eq]
  unfold invEps
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  constructor <;> linarith

end Engel.Bounds
