module

public import Engel.SelectedGroups

@[expose] public section

namespace Engel.Stage
open Subgroup Cone Metric
variable {Y : Stage} {D L : ℝ} {E : Subgroup Y.G}

/-- A bounded fundamental set in the ambient metric. -/
def BoundedDomain (Y : Stage) (E : Subgroup Y.G) (U : Set Y.X) : Prop :=
  ∃ B : ℝ, ∀ x ∈ U, ∃ g ∈ E, dist (g • x) Y.base ≤ B

theorem hull_sample (hd : 0 < D) (hl : 0 < L)
    (ne : (Y.LineCore (Y.orbitSet E Y.base)).Nonempty)
    (x : Y.X) (hx : x ∈ Y.orbitHull D E) :
    ∃ u ∈ Y.orbitHull D E, ∃ v ∈ Y.orbitHull D E,
      2000*L < dist u v ∧ dist u x ≤ 10001*D ∧ dist v x ≤ 10001*D+2001*L := by
  change infDist x (Y.LineCore (Y.orbitSet E Y.base)) ≤ 10000*D at hx
  obtain ⟨_,⟨γ,line,a,b,t,rfl⟩,e⟩ := (infDist_lt_iff ne).mp
    (show infDist x (Y.LineCore (Y.orbitSet E Y.base)) < 10001*D by linarith)
  have mem (s) : γ s ∈ Y.orbitHull D E := by
    have m : γ s ∈ Y.LineCore (Y.orbitSet E Y.base) := ⟨γ,line,a,b,s,rfl⟩
    change infDist (γ s) _ ≤ _
    rw [infDist_zero_of_mem m]; positivity
  have len : dist (γ t) (γ (t+2001*L)) = 2001*L := by
    rw [line,← abs_neg,neg_sub,add_sub_cancel_left,abs_of_pos (by positivity)]
  exact ⟨_,mem t,_,mem (t+2001*L),by linarith,by rw [dist_comm]; exact e.le,
    by linarith [dist_triangle x (γ t) (γ (t+2001*L)),dist_comm x (γ (t+2001*L))]⟩

/-- No tree parametrization is needed for cocompactness. Two samples
in a fixed compact ball identify a translate up to its stabilizer. -/
theorem packing_domain [ProperSpace Y.X] (cover : Y.CompactCover)
    (hd : 0 < D) (hl : 0 < L) (ne : (Y.LineCore (Y.orbitSet E Y.base)).Nonempty)
    (rigid : ∀ g : Y.G, Y.LargeOverlap D L (Y.orbitHull D E)
      ((g • ·) '' Y.orbitHull D E) → g ∈ E) :
    Y.BoundedDomain E (Y.orbitHull D E) := by
  classical
  obtain ⟨K,c,red⟩ := cover
  obtain ⟨R,bd⟩ := c.isBounded.subset_closedBall Y.base
  let U := Y.orbitHull D E
  obtain ⟨S,_,fin,net⟩ := (isCompact_closedBall Y.base (R+10001*D+2001*L)).finite_cover_balls hd
  let fits (p : Y.X × Y.X) (k : Y.G) :=
    ∃ u ∈ U, ∃ v ∈ U, dist (k • u) p.1 < D ∧ dist (k • v) p.2 < D
  have pick (p) : ∃ k, (∃ g, fits p g) → fits p k := by
    by_cases h : ∃ g, fits p g
    · exact ⟨_,fun _ => h.choose_spec⟩
    exact ⟨1,fun z => (h z).elim⟩
  choose k hk using pick
  obtain ⟨B,hB⟩ := ((fin.prod fin).image (fun p => dist (k p • Y.base) Y.base)).bddAbove
  refine ⟨R+B,fun x hx => ?_⟩
  obtain ⟨g,hg⟩ := red x
  have d := mem_closedBall.mp (bd hg)
  obtain ⟨u,hu,v,hv,far,ux,vx⟩ := hull_sample hd hl ne x hx
  have sample (w : Y.X) (e : dist w x ≤ 10001*D+2001*L) :
      ∃ p ∈ S, dist (g • w) p < D := by
    have t := dist_triangle (g • w) (g • x) Y.base
    rw [Y.iso] at t
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp (net (mem_closedBall.mpr (by linarith :
      dist (g • w) Y.base ≤ R+10001*D+2001*L)))
    obtain ⟨m,z⟩ := Set.mem_iUnion.mp hp
    exact ⟨p,m,mem_ball.mp z⟩
  obtain ⟨p,hp,up⟩ := sample u (by linarith)
  obtain ⟨q,hq,vq⟩ := sample v vx
  let a := k (p,q)
  obtain ⟨u',hu',v',hv',e,f⟩ := hk (p,q) ⟨g,u,hu,v,hv,up,vq⟩
  change dist (a • u') p < D at e
  change dist (a • v') q < D at f
  have hit (w z b : Y.X) (hz : z ∈ U) (l : dist (g • w) b < D) (r : dist (a • z) b < D) :
      infDist w (((g⁻¹*a) • ·) '' U) ≤ 5*D := by
    apply (infDist_le_dist_of_mem (Set.mem_image_of_mem _ hz)).trans
    rw [← Y.iso g w,mul_smul,smul_inv_smul]
    linarith [dist_triangle_right (g • w) (a • z) b]
  have m := rigid (g⁻¹*a) ⟨u,v,far,by rw [infDist_zero_of_mem hu]; positivity,
    hit u u' p hu' up e,by rw [infDist_zero_of_mem hv]; positivity,hit v v' q hv' vq f⟩
  have cap : dist (a • Y.base) Y.base ≤ B := hB (Set.mem_image_of_mem _ (show (p,q) ∈ S ×ˢ S from ⟨hp,hq⟩))
  refine ⟨_,E.inv_mem m,?_⟩
  rw [mul_inv_rev,inv_inv,mul_smul,← Y.iso a (a⁻¹ • g • x),smul_inv_smul]
  linarith [dist_triangle_right (g • x) (a • Y.base) Y.base]

/-- Passing to a kernel with finite quotient preserves bounded
fundamental sets, with no bound on the order of the quotient. -/
theorem BoundedDomain.kernel {A B : Type} [Group A] [Group B] [Finite B]
    {U : Set Y.X} (i : A →* Y.G) (q : A →* B) (h : Y.BoundedDomain i.range U) :
    Y.BoundedDomain (q.ker.map i) U := by
  obtain ⟨R,red⟩ := h
  choose f hf using fun t : q.range => t.property
  obtain ⟨M,cap⟩ := (Set.finite_range (fun t => dist (i (f t) • Y.base) Y.base)).bddAbove
  refine ⟨R+M,fun x hx => ?_⟩
  obtain ⟨_,⟨g,rfl⟩,e⟩ := red x hx
  let t : q.range := ⟨q g,g,rfl⟩
  have eq : q (f t) = q g := hf t
  have mem : (f t)⁻¹*g ∈ q.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel]
  have b : dist (i (f t) • Y.base) Y.base ≤ M := cap ⟨t,rfl⟩
  refine ⟨_,mem_map_of_mem i mem,?_⟩
  rw [map_mul,map_inv,mul_smul,← Y.iso (i (f t)) ((i (f t))⁻¹ • i g • x),smul_inv_smul]
  linarith [dist_triangle_right (i g • x) (i (f t) • Y.base) Y.base]

end Engel.Stage
