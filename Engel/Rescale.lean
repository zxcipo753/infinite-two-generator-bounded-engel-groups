module

public import Engel.GeometricLifting
public import Engel.GeometricDisplacement

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y Z : Stage} {L : ℝ}

/-- The metric of the original action is L times the new metric.
No cone is added in this case. -/
theorem rescale_energy (hl : 0 < L) (f : Y.G →* Z.G) (φ : Y.X → Z.X)
    (onto : Function.Surjective φ)
    (sc : ∀ g x, Y.disp g x = L * Z.disp (f g) (φ x)) (a b : Y.G) :
    Y.energy a b ≤ L * Z.energy (f a) (f b) := by
  rw [mul_comm,← div_le_iff₀ hl]
  apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨Z.base⟩)
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := onto y
  rw [div_le_iff₀ hl,mul_comm, mul_max_of_nonneg _ _ hl.le,← sc,← sc]
  exact Y.energy_le _ _ _

theorem empty_lift (hl : 0 < L) (f : Y.G ≃* Z.G) (φ : Y.X → Z.X)
    (onto : Function.Surjective φ)
    (sc : ∀ g x, Y.disp g x = L * Z.disp (f g) (φ x))
    (a h : Z.G) (k : ℕ) {s U : ℝ} (margin : L*s ≤ U)
    (short : ∀ i ≤ k, Z.energy a (W a h i) ≤ s) :
    ∃ x y, f x = a ∧ f y = h ∧ (IsConj a h → IsConj x y) ∧
      ∀ i ≤ k, f (W x y i) = W a h i ∧ Y.energy x (W x y i) ≤ U := by
  obtain ⟨x,rfl⟩ := f.surjective a
  obtain ⟨y,rfl⟩ := f.surjective h
  refine ⟨x,y,rfl,rfl,?_,?_⟩
  · intro h
    obtain ⟨z,e⟩ := isConj_iff.mp h
    obtain ⟨w,rfl⟩ := f.surjective z
    exact isConj_iff.mpr ⟨w,f.injective (by rw [map_mul,map_mul,map_inv,e])⟩
  intro i hi
  have eq : f (W x y i) = W (f x) (f y) i := map_W f.toMonoidHom x y i
  have b := rescale_energy hl f.toMonoidHom φ onto sc x (W x y i)
  simp only [MulEquiv.coe_toMonoidHom,eq] at b
  exact ⟨eq,b.trans ((mul_le_mul_of_nonneg_left (short i hi) hl.le).trans margin)⟩

theorem rescale_bound (hl : 0 < L) (f : Y.G ≃* Z.G) (φ : Y.X → Z.X)
    (onto : Function.Surjective φ)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (eq : ∀ g : Y.G, ∀ x, φ (g • x) = f g • φ x)
    {b A B : ℝ} (bound : Y.DisplacementBound (L*b) B) (cap : B ≤ L*A) :
    Z.DisplacementBound b A := by
  intro S ne x y h
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  let T := f.symm '' S
  have hn : ¬Group.IsVirtuallyCyclic (closure T) := by
    intro vc
    have im : Group.IsVirtuallyCyclic ((closure T).map f.toMonoidHom) :=
      Group.IsVirtuallyCyclic.of_surjective _ (f.toMonoidHom.subgroupMap_surjective _)
    rw [MonoidHom.map_closure] at im
    have he : f.toMonoidHom '' T = S := by
      unfold T
      simp [Set.image_image]
    rw [he] at im
    exact ne im
  apply le_of_mul_le_mul_left _ hl
  rw [← scale]
  apply le_trans _ cap
  apply bound T hn
  rintro _ ⟨g,hg,rfl⟩
  have e (x : Y.X) : Y.disp (f.symm g) x = L*Z.disp g (φ x) := by
    unfold disp
    rw [scale,eq,f.apply_symm_apply]
  unfold Moves
  rw [e,e]
  exact ⟨mul_le_mul_of_nonneg_left (h g hg).1 hl.le,mul_le_mul_of_nonneg_left (h g hg).2 hl.le⟩

end Engel.Stage
