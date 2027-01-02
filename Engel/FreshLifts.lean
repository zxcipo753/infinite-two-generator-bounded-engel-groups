module

public import Engel.OldExterior

@[expose] public section

namespace Engel.ConeAction
open Subgroup
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    {S : Set Z.G}

/-- Geometric part of the first filling hypothesis of Proposition 6.1.
For each infinite-order stabilizer element some axis lies on that rim. -/
def ConeAxes : Prop :=
  ∀ v, ∀ g ∈ A.groupAt v, ¬ IsOfFinOrder g →
    ∃ γ, Y.AxisLine g γ ∧ ∀ t, dist (A.base (γ t)) (A.vertex v) = 10^35

theorem inside_fixes {z : Z.X} (v : A.nodes) (near : dist z v.val < 10^35-100*10^15)
    (move : ∀ g ∈ S, Z.disp g z ≤ 10*10^15) :
    ∀ g ∈ closure S, g • v.val = v.val := by
  suffices h : closure S ≤ MulAction.stabilizer Z.G v.val from fun _ hg => h hg
  apply (closure_le _).mpr
  intro g hg
  change g • v.val = v.val
  by_contra ne
  have d := A.separated (⟨_,A.preserved g _ v.property⟩ : A.nodes) v
    (fun h => ne (congrArg Subtype.val h))
  change 2*(10:ℝ)^35 ≤ dist (g • v.val) v.val at d
  have m := move _ hg
  unfold Stage.disp at m
  linarith [dist_triangle (g • v.val) (g • z) v.val,dist_triangle (g • z) z v.val,
    Z.iso g v.val z,dist_comm z (g • z),dist_comm z v.val]

theorem outside_path (hyp : Hyperbolic Z.X (10^8))
    (v : A.nodes) (fix : ∀ g ∈ closure S, g • v.val = v.val)
    (unique : ∀ w : A.nodes, (∀ g ∈ closure S, g • w.val = w.val) → w = v)
    {x y : Z.X} (move : ∀ g ∈ S, Z.disp g x ≤ 10^15)
    (on : dist x y + dist y v.val = dist x v.val) (ext : 10^35-100*10^15 ≤ dist y v.val) :
    A.outside (10^15) y ∧ ∀ g ∈ S, Z.disp g y ≤ 2*10^15 := by
  have m (g : Z.G) (hg : g ∈ S) : Z.disp g y ≤ 2*10^15 := by
    have e : Z.disp g v.val ≤ 10^15 := by
      rw [Stage.disp,fix _ (subset_closure hg),dist_self]; norm_num
    exact (Stage.segment_disp hyp (move _ hg) e on).trans (by norm_num)
  refine ⟨fun w => ?_,m⟩
  by_contra! near
  have eq := unique w (A.inside_fixes w near (fun g hg => (m g hg).trans (by norm_num)))
  exact near.not_ge (eq.symm ▸ ext)

theorem turn_witness {v : A.nodes} (lift : LocalLifts f (A.groupAt v))
    (fresh : ¬ Old f (closure S)) (T : Set Y.G) (sub : T ⊆ A.groupAt v)
    (image : S ⊆ f '' T) (w : A.V) (move : ∀ g ∈ T, dist w (g • w) ≤ 10*10^15) :
    ∃ g ∈ A.groupAt v, ¬ IsOfFinOrder g ∧ dist w (g • w) ≤ 20*10^15 := by
  by_contra! bad
  have test (g : Y.G) (hg : g ∈ A.groupAt v) (h : dist w (g • w) ≤ 20*10^15) : IsOfFinOrder g :=
    by_contra fun ne => h.not_gt (bad g hg ne)
  have fin := lift.turns T sub
    (fun g hg => test g (sub hg) ((move g hg).trans (by norm_num))) (by
      intro g hg h hh
      apply test _ ((A.groupAt v).mul_mem (sub hg) (sub hh))
      rw [mul_smul]
      linarith [dist_triangle w (g • w) (g • h • w),A.iso g w (h • w),move g hg,move h hh])
  apply fresh
  refine ⟨closure T,fin,?_⟩
  rw [MonoidHom.map_closure]
  exact closure_mono image

theorem new_exterior (hl : 10^20 ≤ L) (ch : A.Chords) (axes : A.ConeAxes)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (v : A.nodes) (lift : LocalLifts f (A.groupAt v))
    (fresh : ¬ Old f (closure S)) (fix : ∀ g ∈ closure S, g • v.val = v.val)
    (unique : ∀ w : A.nodes, (∀ g ∈ closure S, g • w.val = w.val) → w = v)
    {x : Z.X} (ext : A.outside (10^15) x) (move : ∀ g ∈ S, Z.disp g x ≤ 10^15) :
    dist x v.val ≤ 10^35+1400*10^15 := by
  let R := (10:ℝ)^35-100*10^15
  have hb : (0:ℝ) < 10^15 := by norm_num
  have big : 1000*(10:ℝ)^15 ≤ 10^35 := by norm_num
  obtain ⟨z,_,e,d⟩ := seg' v.val x R (by unfold R; norm_num) ((ext v).trans_eq (dist_comm _ _))
  have on : dist x z + dist z v.val = dist x v.val := by
    linarith [dist_comm x z,dist_comm z v.val,dist_comm x v.val]
  have ez : dist z v.val = R := (dist_comm _ _).trans e
  obtain ⟨u,hu,du⟩ := A.approx v z hb
  rw [← hu] at on ez
  obtain ⟨eu,mu⟩ := A.outside_path hyp' v fix unique move on ez.ge
  let T : Set Y.G := {g | f g ∈ S ∧ dist u (g • u) ≤ 10*10^15}
  have image : S ⊆ f '' T := by
    intro g hg
    have m := (mu g hg).trans (by norm_num : 2*(10:ℝ)^15 ≤ 10*10^15)
    obtain ⟨h,fh,dh,_⟩ := A.preferred hb big eu g m
    exact ⟨h,⟨fh.symm ▸ hg,dh.trans_le m⟩,fh⟩
  have sub : T ⊆ A.groupAt v := by
    intro g hg
    by_contra out
    rw [← hu] at du
    unfold R at ez
    linarith [A.separated_up v g out,hg.2,dist_triangle (A.vertex v) u (g • A.vertex v),
      dist_triangle u (g • u) (g • A.vertex v),A.iso g u (A.vertex v),dist_comm u (A.vertex v)]
  obtain ⟨w,hw,mw⟩ := A.along_set hb big seg' T u x (fun _ hg => hg.2) (by
    intro y hy
    have i : dist x y + dist y v.val = dist x v.val := by
      linarith [dist_triangle x y v.val,dist_triangle y (A.project u) v.val,
        dist_comm x y,dist_comm (A.project u) y,dist_comm x (A.project u)]
    have j : R ≤ dist y v.val := by
      linarith [dist_comm x (A.project u),dist_comm y x,dist_nonneg (x := A.project u) (y := y)]
    obtain ⟨ey,my⟩ := A.outside_path hyp' v fix unique move i j
    exact ⟨ey,fun g hg => (my _ hg.1).trans (by norm_num)⟩)
  obtain ⟨g,hg,inf,small⟩ := A.turn_witness lift fresh T sub image w mw
  obtain ⟨γ,a,rim⟩ := axes v g hg inf
  obtain ⟨p,hp⟩ := A.radial_near hb.le w (by rw [hw]; exact ext)
  have cost : dist (A.base p) (A.base (g • p)) ≤ 300*10^15 := by
    rw [A.action]
    linarith [dist_triangle (A.base p) w (g • A.base p),dist_triangle w (g • w) (g • A.base p),
      A.iso g w (A.base p),dist_comm w (A.base p)]
  obtain ⟨s,hs⟩ := A.near_axis hl ch seg hyp width inf a cost
  rw [← hw,← (A.vertex_spec v).2]
  apply (Cone.quotient_short A.quotient _ _).trans
  linarith [dist_triangle w (A.base p) (A.vertex v),dist_triangle (A.base p) (A.base (γ s)) (A.vertex v),
    rim s]

end Engel.ConeAction
