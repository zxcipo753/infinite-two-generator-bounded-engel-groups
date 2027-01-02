module

public import Engel.EmptyFilling
public import Engel.SelectedFilling

@[expose] public section

namespace Engel
open Subgroup Bounds NC

structure Geometry (Y : Stage) : Prop where
  proper : ProperSpace Y.X
  discrete : ProperlyDiscontinuousSMul Y.G Y.X
  cover : Y.CompactCover
  segments : Y.Segments
  hyperbolic : Hyperbolic Y.X (10^8)

/-- Data at one positive stage. In particular the marked pair stays
short and the first relations remain true in every subsequent group. -/
structure PositiveStage (u b : ℕ) (r : Size) where
  Y : Stage
  geom : Geometry Y
  retained : Retained Y u r
  mark : Words →* Y.G
  onto : Function.Surjective mark
  relations : ∀ j, mark (initial j b) = 1
  short : ∀ j, Y.disp (mark (FreeGroup.of j)) Y.base ≤ 2*10^31
  survives : ∃ w, mark w ≠ 1 ∧ Y.disp (mark w) Y.base ≤ 2*10^31
  length : ∀ g, ¬ IsOfFinOrder g → ∃ t, Y.Stable g t ∧ 1/((invEps u:ℝ)*cutoff (10^15)) ≤ t
  square : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*10^35

def Stage.Active (Y : Stage) (d : Scales) : Prop :=
  (∃ a t, ¬ IsOfFinOrder a ∧ Y.Stable a t ∧ t ≤ 10^31) ∨
  ∃ a b, IsOfFinOrder a ∧ IsOfFinOrder b ∧ d.ell ≤ Y.energy a b ∧ Y.energy a b ≤ 3*d.ell

structure RegularStep (Y Z : Stage) (u : ℕ) (d : Scales) (r : Size) where
  geom : Geometry Z
  f : Y.G →* Z.G
  cone : ConeAction Y Z f (invEps u) (10^35)
  base : cone.project (cone.base Y.base) = Z.base
  chords : cone.Chords
  radii : cone.Radii
  axes : cone.ConeAxes
  models : ∀ v, cone.StabilizerInput v r
  lengths : cone.LengthFloor
  empty : IsEmpty cone.nodes → Function.Injective f
  kill : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 → IsOfFinOrder (f a)
  selects : ∀ a h, IsOfFinOrder a → IsOfFinOrder h →
    d.ell ≤ Y.energy a h → Y.energy a h ≤ 3*d.ell →
    ∃ v : cone.nodes, f a • v.val = v.val ∧ f (W a h d.m) • v.val = v.val

variable {Y Z : Stage} {u b : ℕ} {r : Size} {d : Scales}

theorem PositiveStage.non_elementary (S : PositiveStage u b r) :
    ¬ Group.IsVirtuallyCyclic S.Y.G := by
  intro vc
  obtain ⟨w,hw,_⟩ := S.survives
  have : Nontrivial S.Y.G := ⟨S.mark w,1,hw⟩
  have := initial_perfect S.mark S.onto S.relations
  have h := elementary_class S.retained.history (odd r) (by have := r.two; omega) ⊤ inferInstance
  have : Group.IsNilpotent (⊤ : Subgroup S.Y.G) := nilpotent_iff_lowerCentralSeries.mpr ⟨_,h⟩
  exact Group.IsPerfect.not_isNilpotent S.Y.G (Group.nilpotent_of_mulEquiv Subgroup.topEquiv)

/-- The initial hypotheses of (10) follow already from the tree gap. -/
theorem Geometry.initial_bound (geo : Geometry Y)
    (free : ∀ a : Y.G, IsOfFinOrder a → a = 1)
    (tree : ∀ a t, Y.Stable a t → 0 < t → 10^31 < t) (u : ℕ) :
    Y.DisplacementBound (10^15) (Bounds.A u) := by
  have := geo.proper
  have := geo.discrete
  intro S non x y move
  have eq : closure S = ⊥ := by
    apply eq_bot_iff.mpr
    rw [closure_le]
    intro a ha
    apply mem_bot.mpr
    apply free
    by_contra inf
    obtain ⟨t,pos,h⟩ := Stage.positive_length geo.cover geo.segments geo.hyperbolic
      (by norm_num) inf
    linarith [tree a t h pos,Stage.stable_le h x,(move a ha).1]
  rw [eq] at non
  exact (non inferInstance).elim

theorem mark_control {f : Y.G →* Z.G} (A : ConeAction Y Z f (invEps u) (10^35))
    (base : A.project (A.base Y.base) = Z.base) (q : Words →* Y.G) (w : Words)
    (small : Y.disp (q w) Y.base ≤ 2*10^31) :
    Z.disp (f (q w)) Z.base ≤ 2*10^31 ∧ (q w ≠ 1 → f (q w) ≠ 1) := by
  have big := Bounds.width u
  exact ⟨(A.contracted (by linarith) base _).trans (by linarith),
    fun ne => A.survives (by linarith) Y.base _ ne (by linarith)⟩

namespace PositiveStage

noncomputable def advance (cls : r.c = c u) (S : PositiveStage u b r)
    (step : RegularStep S.Y Z u d r) : PositiveStage u b r := by
  have := S.geom.proper
  have := S.geom.discrete
  have := step.geom.proper
  have := step.geom.discrete
  let q := step.f.comp S.mark
  have gen : Function.Surjective q := step.cone.epi.comp S.onto
  have ret := S.retained.advance cls step.cone S.geom.cover S.geom.segments S.geom.hyperbolic
    step.geom.cover step.geom.segments step.geom.hyperbolic step.chords
    (.inr ⟨step.radii,step.axes,step.models,step.lengths⟩) q gen
  have models := fun v => step.cone.model_of_compatible v (step.cone.from_stabilizer (step.models v))
  have sq := step.cone.restore_squares (finite_scale u) step.chords step.radii step.axes
    S.geom.segments S.geom.hyperbolic S.retained.width S.retained.finite step.geom.cover
    step.geom.segments step.geom.hyperbolic ret.width models step.lengths ret.history
  refine ⟨Z,step.geom,ret,q,gen,?_,fun j => (mark_control step.cone step.base S.mark _ (S.short j)).1,
    ?_,step.cone.restore_length step.geom.segments step.geom.hyperbolic step.kill,
    step.cone.square_bound sq⟩
  · intro j
    rw [show q = _ from rfl,MonoidHom.comp_apply,S.relations,map_one]
  obtain ⟨w,hw,small⟩ := S.survives
  have k := mark_control step.cone step.base S.mark w small
  exact ⟨w,k.2 hw,k.1⟩

theorem step_exists (cls : r.c = c u) (S : PositiveStage u b r)
    (active : S.Y.Active d → ∃ Z, Nonempty (RegularStep S.Y Z u d r)) :
    ∃ Z, Nonempty (RegularStep S.Y Z u d r) := by
  by_cases a : S.Y.Active d
  · exact active a
  have := S.geom.proper
  have := S.geom.discrete
  have no (g) (hg : ¬ IsOfFinOrder g) (t) (h : S.Y.Stable g t) : 10^31 < t :=
    lt_of_not_ge (fun le => a (Or.inl ⟨g,t,hg,h,le⟩))
  obtain ⟨Z,f,A,proper,disc,cov,seg,hyp,bp,inj,_,ch,rad,ax,up,len,_,_,kill,selects,_⟩ :=
    empty_filling cls S.retained S.geom.cover S.geom.segments S.geom.hyperbolic S.mark S.onto
      no d (fun x y hx hy lo hi => a (Or.inr ⟨x,y,hx,hy,lo,hi⟩))
  exact ⟨Z,⟨⟨⟨proper,disc,cov,seg,hyp⟩,f,A,bp,ch,rad,ax,up,len,fun _ => inj,kill,selects⟩⟩⟩

end PositiveStage
end Engel
