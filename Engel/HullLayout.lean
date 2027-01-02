module

public import Engel.ScaledCarriers

@[expose] public section

namespace Engel.Cone
open Bounds Stage Metric
variable {Y Z : Stage} {u : ℕ} {σ : NC.Size}

def Family.Small {L ρ : ℝ} (C : Family Y L ρ) : Prop :=
  C.δ ≤ 1/10^1000 ∧ (∀ U ∈ C.F, IsClosed U) ∧
  ∀ U ∈ C.F, ∀ V ∈ C.F, U ≠ V → ∀ x y : C.X,
    infDist x U ≤ 5*C.δ → infDist x V ≤ 5*C.δ →
    infDist y U ≤ 5*C.δ → infDist y V ≤ 5*C.δ → dist x y ≤ 1/10^1000

/-- The frame records only the change of scale and the comparisons
on the unscaled stage. Its piece set is defined below. -/
structure Layout (Y Z : Stage) [MulAction Y.G Z.X] (u : ℕ) (σ : NC.Size) where
  geo : Geometry Y
  ret : Y.PairData u σ
  cls : σ.c = c u
  pair : Y.PairGeometry u
  φ : Y.X ≃ Z.X
  scale : ∀ x y, dist x y = (invEps u:ℝ)*dist (φ x) (φ y)
  equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x

namespace Layout
variable [MulAction Y.G Z.X] (A : Layout Y Z u σ)

def carrier (E : Subgroup Y.G) := A.φ '' Y.orbitHull (10^8) E

def sites := A.carrier '' Y.selected u

theorem positive (u : ℕ) : (0:ℝ) < invEps u := lt_of_lt_of_le (by norm_num) (width u)

include A in
theorem candidates : Y.Candidates (10^8) (L u) (Y.pairsAt u) (Y.orbitHull (10^8)) :=
  comparison_candidates A.geo A.ret A.cls A.pair.compare

include A in
theorem core {E : Subgroup Y.G} (he : E ∈ Y.selected u) :
    (Y.LineCore (Y.orbitSet E Y.base)).Nonempty := by
  have := A.geo.proper
  have := A.geo.discrete
  obtain ⟨_,pos,g,m,st⟩ := selected_spectrum A.candidates he
  obtain ⟨γ,ax⟩ := axis_exists A.geo.cover A.geo.segments A.geo.hyperbolic (by norm_num)
    (stable_infinite st pos)
  exact ⟨_,ax.in_core m 0⟩

theorem thick {E : Subgroup Y.G} (he : E ∈ Y.selected u) :
    A.carrier E = collar (A.φ '' Y.LineCore (Y.orbitSet E Y.base)) (10000*10^8/(invEps u:ℝ)) :=
  scale_collar A.φ (positive _) A.scale (A.core he) _

include A in
theorem unscaled {E : Subgroup Y.G} (he : E ∈ Y.selected u) : Strong (10^8) (Y.orbitHull (10^8) E) := by
  have := A.geo.proper
  exact thick_strong A.geo.segments A.geo.hyperbolic (by norm_num) (A.core he)

theorem strong (U : Set Z.X) (h : U ∈ A.sites) : Strong (10^8/(invEps u:ℝ)) U := by
  obtain ⟨E,he,rfl⟩ := h
  exact (A.unscaled he).rescale A.φ (positive u) A.scale

theorem closed (U : Set Z.X) (h : U ∈ A.sites) : IsClosed U := by
  obtain ⟨E,he,rfl⟩ := h
  rw [A.thick he]
  exact isClosed_le (continuous_infDist_pt _) continuous_const

theorem moved (g : Y.G) (E : Subgroup Y.G) :
    (g • ·) '' A.carrier E = A.carrier (E.map (MulAut.conj g).toMonoidHom) := by
  unfold carrier
  rw [orbit_hull_image,Set.image_image,Set.image_image]
  simp only [A.equiv]

theorem invariant (g : Y.G) (U) (h : U ∈ A.sites) : (g • ·) '' U ∈ A.sites := by
  obtain ⟨E,he,rfl⟩ := h
  exact ⟨_,selected_invariant A.candidates he g,(A.moved g E).symm⟩

theorem stabilizer {E : Subgroup Y.G} (he : E ∈ Y.selected u) (g : Y.G) :
    (g • ·) '' A.carrier E = A.carrier E ↔ g ∈ E := by
  rw [A.moved,carrier,carrier,Set.image_injective.mpr A.φ.injective |>.eq_iff,orbit_hull_image]
  exact selected_stabilizer A.candidates A.geo A.pair.directed he g

theorem overlap (U) (hu : U ∈ A.sites) (V) (hv : V ∈ A.sites) (ne : U ≠ V)
    (x y : Z.X) (hx : infDist x U ≤ 5*(10^8/(invEps u:ℝ)))
    (kx : infDist x V ≤ 5*(10^8/(invEps u:ℝ)))
    (hy : infDist y U ≤ 5*(10^8/(invEps u:ℝ)))
    (ky : infDist y V ≤ 5*(10^8/(invEps u:ℝ))) : dist x y ≤ 1/10^1000 := by
  obtain ⟨E,he,rfl⟩ := hu
  obtain ⟨B,hb,rfl⟩ := hv
  obtain ⟨z,rfl⟩ := A.φ.surjective x
  obtain ⟨w,rfl⟩ := A.φ.surjective y
  have near (S) (hs : S ∈ Y.selected u) (v : Y.X)
      (t : infDist (A.φ v) (A.carrier S) ≤ 5*(10^8/(invEps u:ℝ))) :
      infDist v (Y.orbitHull (10^8) S) ≤ 5*10^8 := by
    rw [scale_inf A.φ (positive u) A.scale (A.unscaled hs).nonempty]
    apply (mul_le_mul_of_nonneg_left t (positive u).le).trans
    rw [mul_left_comm,mul_div_cancel₀ _ (positive u).ne']
  apply le_trans _ (cancellation_margins u).2
  rw [le_div_iff₀' (positive u),← A.scale]
  by_contra! far
  exact A.pair.separate A.geo A.ret A.cls he hb (fun eq => ne (congrArg A.carrier eq))
    ⟨z,w,far,near _ he _ hx,near _ hb _ kx,near _ he _ hy,near _ hb _ ky⟩

abbrev Index := ↥(pieces _ A.sites A.strong)

theorem orbits : ∃ S : Set A.Index, S.Finite ∧
    ∀ W, ∃ g : Y.G, translate A.strong A.invariant g W ∈ S := by
  obtain ⟨T,fin,_,reduce⟩ := selected_orbits A.candidates A.geo A.ret A.cls
  let f : A.Index → Set Z.X := fun W => W.val.carrier
  have inj : Function.Injective f := fun _ _ e => piece_ext A.strong e
  refine ⟨f ⁻¹' (A.carrier '' T),(fin.image _).preimage inj.injOn,?_⟩
  intro W
  obtain ⟨E,he,e⟩ := carrier_mem A.strong W
  obtain ⟨g,hg⟩ := reduce E he
  refine ⟨g,_,hg,?_⟩
  change A.carrier _ = (g • ·) '' W.val.carrier
  rw [← e,A.moved]

end Layout
end Engel.Cone
