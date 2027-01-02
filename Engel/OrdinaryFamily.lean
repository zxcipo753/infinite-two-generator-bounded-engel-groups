module

public import Engel.HullLayout

@[expose] public section

namespace Engel.Cone
open Bounds Stage Subgroup Real
variable {Z : Stage} {u : ℕ} {σ : NC.Size} {T : PositiveStage u (blocks u) σ}
  [MulAction T.Y.G Z.X] [ProperSpace Z.X]
  (A : Layout T.Y Z u σ) (seg : Z.Segments)

include seg in
theorem Layout.intrinsic_domain {E N : Subgroup T.Y.G} (W : A.Index)
    (he : E ∈ T.Y.selected u) (car : W.val.carrier = A.carrier E)
    (h : T.KernelOn E N) :
    ∃ K : Set (Direction W), IsCompact K ∧
      ∀ x ∈ W.val.carrier, ∃ g ∈ N, ∃ y ∈ K, g • x = y.x := by
  obtain ⟨B,red⟩ := h.domain
  have hl := Layout.positive u
  refine ⟨_,compact_directions seg ((A.core he).image A.φ) (by positivity)
    (car.trans (A.thick he)) (isCompact_closedBall (A.φ T.Y.base) (B/(invEps u:ℝ))),?_⟩
  intro z hz
  rw [car] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  obtain ⟨g,hg,d⟩ := red x hx
  refine ⟨g,hg,⟨g • A.φ x,?_⟩,?_,rfl⟩
  · rw [car]
    have m := Set.mem_image_of_mem (g • ·) (show A.φ x ∈ A.carrier E from ⟨x,hx,rfl⟩)
    rwa [(A.stabilizer he g).mpr (h.sub hg)] at m
  apply Metric.mem_closedBall.mpr
  change dist (g • A.φ x) (A.φ T.Y.base) ≤ B/(invEps u:ℝ)
  rw [← A.equiv,le_div_iff₀' hl,← A.scale]
  exact d

include A

omit [ProperSpace Z.X] in
theorem Layout.kernel_move {E N : Subgroup T.Y.G} (h : T.KernelOn E N)
    (g : T.Y.G) (m : g ∈ N) (ne : g ≠ 1) (z : Z.X) :
    π*sinh (10^35) ≤ dist z (g • z) := by
  obtain ⟨x,rfl⟩ := A.φ.surjective z
  rw [← A.equiv]
  have hl := Layout.positive u
  apply le_of_mul_le_mul_left _ hl
  rw [← A.scale]
  exact le_trans (mul_le_mul_of_nonneg_left (by
    have t : 0 ≤ π*sinh (10^35) := mul_nonneg pi_pos.le (sinh_nonneg_iff.mpr (by norm_num))
    linarith) hl.le) (h.floor g m ne x)

include seg in
theorem Layout.ordinary_family (hyp : Hyperbolic Z.X (10^8/(invEps u:ℝ)))
    (cls : σ.c = c u) (hp : P u < σ.p) (rounding : sinh (10^35) ≤ (u:ℝ))
    (d : Scales) (ell : d.ell = unitLength u) (count : d.m = m u) :
    ∃ C : Family T.Y (invEps u) (10^35), C.Small ∧ C.Ordinary d σ := by
  have := T.geom.proper
  have := T.geom.discrete
  have hl := Layout.positive u
  have hd : (10:ℝ)^8/(invEps u:ℝ) ≤ 1/10^1000 := (cancellation_margins u).1
  have choices (W : A.Index) :
      ∃ E N, E ∈ T.Y.selected u ∧ W.val.carrier = A.carrier E ∧ T.KernelOn E N := by
    obtain ⟨E,he,e⟩ := carrier_mem A.strong W
    obtain ⟨N,h⟩ := T.kernel_exists cls hp rounding A.pair E he
    exact ⟨E,N,he,e.symm,h⟩
  choose E N he car ker using choices
  let C : Family T.Y (invEps u) (10^35) := {
    X := Z.X
    metric := Z.metric
    act := inferInstanceAs (MulAction T.Y.G Z.X)
    δ := 10^8/(invEps u:ℝ)
    positive := by positivity
    small := hd.trans (by gcongr; exact (by norm_num : (1000:ℝ) ≤ 10^3).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    radius := by norm_num
    factor := hl
    hyp := hyp
    seg := by
      intro x y s hs hi
      obtain ⟨z,_,e,f⟩ := seg x y s hs hi
      exact ⟨z,show dist x z + dist z y = dist x y by linarith,e,f⟩
    φ := A.φ
    onto := A.φ.surjective
    scale := A.scale
    equiv := A.equiv
    F := A.sites
    strong := A.strong
    inv := A.invariant
    N := N
    fix := by
      intro W g hg
      rw [car]; exact (A.stabilizer (he W) g).mpr ((ker W).sub hg)
    move := fun W => A.kernel_move (ker W)
    orbits := A.orbits
    compact := fun W => A.intrinsic_domain seg W (he W) (car W) (ker W) }
  have stab (W : A.Index) : C.E W = E W := by
    ext g
    rw [C.mem_E,car]
    exact A.stabilizer (he W) g
  have appears (H : Subgroup T.Y.G) (m : H ∈ T.Y.selected u) :
      ∃ W : C.Index, C.E W = H := by
    let V : A.sites := ⟨_,H,m,rfl⟩
    let W : A.Index := ⟨strongPiece V.val (A.strong _ V.property),V,rfl⟩
    refine ⟨W,?_⟩
    ext g
    rw [C.mem_E]; exact A.stabilizer m g
  obtain ⟨models,long⟩ := Family.chosen_estimates T C rounding cls hp
    (fun W => (ker W).chosen C W (stab W) rfl)
  refine ⟨C,⟨hd,A.closed,A.overlap⟩,⟨?_,models,long,?_,?_⟩⟩
  · intro W g hg inf
    rw [stab] at hg
    obtain ⟨γ,ax⟩ := axis_exists T.geom.cover T.geom.segments T.geom.hyperbolic (by norm_num) inf
    refine ⟨γ,ax,fun t => ?_⟩
    change A.φ (γ t) ∈ (show A.Index from W).val.carrier
    rw [car]
    exact ⟨_,ax.in_hull hg (by norm_num) t,rfl⟩
  · intro g inf t st le
    obtain ⟨v,pos,sv⟩ := positive_length T.geom.cover T.geom.segments T.geom.hyperbolic
      (by norm_num) inf
    have p : 0 < t := pos.trans_eq (tendsto_nhds_unique (sv T.Y.base) (st T.Y.base))
    obtain ⟨W,e⟩ := appears (powerGroup g) (Or.inr ⟨g,t,p,st,le,rfl⟩)
    exact ⟨W,by rw [e]; exact powerGroup_self g⟩
  intro a b ha hb lo hi
  rw [ell] at lo hi
  obtain ⟨H,hH,le⟩ := selected_pairs A.candidates T.geom ha hb lo hi
  obtain ⟨W,e⟩ := appears H hH
  exact ⟨W,by rw [e,count]; exact le⟩

end Engel.Cone
