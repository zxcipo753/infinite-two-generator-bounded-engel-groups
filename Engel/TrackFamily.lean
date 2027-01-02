module

public import Engel.TrackScale

@[expose] public section

namespace Engel.Cayley
open FreeGroup

open Bounds Cone Metric Real
open scoped Pointwise
variable {Z : Stage} [MulAction Words Z.X] {u : ℕ} {i : Bool} {g : Words}

structure Frame (Z : Stage) [MulAction Words Z.X] (u : ℕ) where
  φ : Point ≃ Z.X
  scale : ∀ p q, dist p q = (invEps u:ℝ)*dist (φ p) (φ q)
  equiv : ∀ (g : Words) p, φ (g • p) = g • φ p

namespace Frame
variable (A : Frame Z u)

def carrier (i : Bool) (g : Words) := A.φ '' track i (blocks u) g

def sites := {S | ∃ i g, S = A.carrier i g}

theorem strong (U : Set Z.X) (h : U ∈ A.sites) : Strong (10^8/(invEps u:ℝ)) U := by
  obtain ⟨i,g,rfl⟩ := h
  exact (track_strong i _ g).rescale A.φ (Layout.positive u) A.scale

theorem closed (U : Set Z.X) (h : U ∈ A.sites) : IsClosed U := by
  obtain ⟨i,g,rfl⟩ := h
  have cont : Continuous A.φ.symm := by
    refine Metric.continuous_iff.mpr (fun x ε he => ⟨ε/(invEps u:ℝ),
      div_pos he (Layout.positive _),fun y h => ?_⟩)
    rw [A.scale,A.φ.apply_symm_apply,A.φ.apply_symm_apply]
    exact (lt_div_iff₀' (Layout.positive _)).mp h
  rw [carrier,Equiv.image_eq_preimage_symm]
  exact (track_closed _ _ _).preimage cont

theorem moved (i : Bool) (w g : Words) :
    (w • ·) '' A.carrier i g = A.carrier i (w*g) := by
  rw [carrier,carrier,← track_image,Set.image_image,Set.image_image]
  simp only [A.equiv]

theorem invariant (w : Words) (U : Set Z.X) (h : U ∈ A.sites) :
    (w • ·) '' U ∈ A.sites := by
  obtain ⟨i,g,rfl⟩ := h
  exact ⟨_,_,A.moved i w g⟩

abbrev Index := ↥(pieces _ A.sites A.strong)

theorem orbits : ∃ S : Set A.Index, S.Finite ∧
    ∀ W, ∃ w : Words, translate A.strong A.invariant w W ∈ S := by
  let f : A.Index → Set Z.X := fun W => W.val.carrier
  have inj : Function.Injective f := fun _ _ e => piece_ext A.strong e
  refine ⟨f ⁻¹' Set.range (fun i => A.carrier i 1),
    (Set.finite_range _).preimage inj.injOn,fun W => ?_⟩
  obtain ⟨i,g,e⟩ := carrier_mem A.strong W
  refine ⟨g⁻¹,i,?_⟩
  change A.carrier i 1 = (g⁻¹ • ·) '' W.val.carrier
  rw [e,A.moved,inv_mul_cancel]

theorem separate (U) (hu : U ∈ A.sites) (V) (hv : V ∈ A.sites) (ne : U ≠ V)
    (x y : Z.X) (hx : infDist x U ≤ 5*(10^8/(invEps u:ℝ)))
    (kx : infDist x V ≤ 5*(10^8/(invEps u:ℝ)))
    (hy : infDist y U ≤ 5*(10^8/(invEps u:ℝ)))
    (ky : infDist y V ≤ 5*(10^8/(invEps u:ℝ))) : dist x y ≤ 1/10^1000 := by
  obtain ⟨i,g,rfl⟩ := hu
  obtain ⟨j,h,rfl⟩ := hv
  obtain ⟨p,rfl⟩ := A.φ.surjective x
  obtain ⟨q,rfl⟩ := A.φ.surjective y
  have near {i : Bool} {g : Words} {z : Point}
      (e : infDist (A.φ z) (A.carrier i g) ≤ 5*(10^8/(invEps u:ℝ))) :
      infDist z (track i (blocks u) g) ≤ unit/2 := by
    rw [scale_inf A.φ (Layout.positive u) A.scale (track_strong _ _ _).nonempty]
    apply (mul_le_mul_of_nonneg_left e (Layout.positive u).le).trans
    rw [mul_left_comm,mul_div_cancel₀ _ (Layout.positive u).ne',unit]
    norm_num
  apply le_trans _ (initial_margin u)
  rw [le_div_iff₀' (Layout.positive u),← A.scale]
  by_contra! far
  obtain ⟨rfl,z,rfl⟩ := track_overlap (many_blocks u) (near hx) (near hy) (near kx) (near ky) far
  exact ne (by rw [carrier,carrier,track_advance])

noncomputable def kernel (W : A.Index) : Subgroup Words := MulAction.stabilizer Words W.val.carrier

theorem member (W : A.Index) (w : Words) :
    w ∈ A.kernel W ↔ (w • ·) '' W.val.carrier = W.val.carrier := Iff.rfl

theorem floor (rounding : sinh (10^35) ≤ (u:ℝ)) (W : A.Index)
    (w : Words) (m : w ∈ A.kernel W) (ne : w ≠ 1) (z : Z.X) :
    π*sinh (10^35) ≤ dist z (w • z) := by
  obtain ⟨i,g,e⟩ := carrier_mem A.strong W
  obtain ⟨p,rfl⟩ := A.φ.surjective z
  rw [A.member,e,A.moved,carrier,carrier,Set.image_injective.mpr A.φ.injective |>.eq_iff,
    ← track_image] at m
  have hp : 0 ≤ π*sinh (10^35) := mul_nonneg pi_pos.le (sinh_nonneg_iff.mpr (by norm_num))
  apply le_of_mul_le_mul_left _ (Layout.positive u)
  rw [← A.equiv,← A.scale]
  exact (mul_le_mul_of_nonneg_left (by linarith : π*sinh (10^35) ≤ 10*π*sinh (10^35))
    (Layout.positive u).le).trans ((period_margin i u rounding).trans
      (track_floor (many_blocks u) m ne p))

end Frame
end Engel.Cayley
