module

public import Engel.QuotientComparison
public import Engel.StageInduction

@[expose] public section

namespace Engel.Cone.Family
open Subgroup
variable {Y : Stage} {L ρ D b : ℝ}

structure Realization (P : Family Y L ρ) where
  Z : Stage
  geom : Geometry Z
  f : Y.G →* Z.G
  A : ConeAction Y Z f L ρ
  ι : P.V ≃ A.V
  ker : f.ker = P.J
  metric : ∀ u v, dist (ι u) (ι v) = glued u v
  action : ∀ g u, ι (rotate P.strong P.inv g u) = g • ι u
  base : ∀ x, A.base x = ι (.base (P.φ x))
  tips : A.apex = Set.range (fun W => ι (.apex W))
  cover : IsCoveringMapOn A.project A.nodesᶜ
  mark : A.project (A.base Y.base) = Z.base
  chords : A.Chords
  radii : A.Radii
  inter : ∀ W, P.E W ⊓ f.ker = P.N W

/-- Construct the quotient with the normal closure as kernel. The
two global hypotheses concern only distances and translates upstairs. -/
theorem realize {P : Family Y L ρ} (geo : Geometry Y) (dev : P.Development D)
    (joint : P.JointLifts b) (budget : D+3*b/2 ≤ 10^8) : Nonempty P.Realization := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨dom⟩ := P.domains
  obtain ⟨Z,f,A,ι,ker,met,act,base,tips,cov,bp,pr,di,co,se,ch,rad⟩ :=
    metric_quotient P.radius P.factor geo.cover P.positive P.small P.hyp P.seg
      P.strong P.inv P.φ P.onto P.scale P.equiv P.J dom (fun p t _ => dev.displacement p t)
  have hyp := P.transfer dev.hyperbolic joint A ι ker met act
  have geom : Geometry Z := ⟨pr,di,co,se,fun x y z o => by linarith [hyp x y z o]⟩
  exact ⟨⟨Z,geom,f,A,ι,ker,met,act,base,tips,cov,bp,ch,rad,fun W => by
    rw [ker,dev.intersection]⟩⟩

namespace Realization
variable {P : Family Y L ρ} (R : P.Realization)

theorem identify (v : R.A.nodes) :
    ∃ W : P.Index, R.A.vertex v = R.ι (.apex W) ∧ R.A.groupAt v = P.E W := by
  have h := (R.A.vertex_spec v).1
  rw [R.tips] at h
  obtain ⟨W,hw⟩ := h
  refine ⟨W,hw.symm,?_⟩
  ext g
  exact (R.A.groupAt_piece P.strong P.inv R.ι R.action v W hw.symm g).trans (P.mem_E W g).symm

/-- The quotient isomorphism uses the specified local N, restricted
to the stabilizer of the chosen lift, and respects the projection. -/
theorem apex_quotient (v : R.A.nodes) :
    ∃ (W : P.Index) (_normal : ((P.N W).subgroupOf (R.A.groupAt v)).Normal),
      R.A.vertex v = R.ι (.apex W) ∧ R.A.groupAt v = P.E W ∧
      ∃ e : (R.A.groupAt v ⧸ (P.N W).subgroupOf (R.A.groupAt v)) ≃*
          MulAction.stabilizer R.Z.G v.val,
        ∀ x : R.A.groupAt v, (e (QuotientGroup.mk x)).val = R.f x.val := by
  obtain ⟨W,tip,eq⟩ := R.identify v
  have h : R.f.ker.comap (R.A.groupAt v).subtype = (P.N W).subgroupOf (R.A.groupAt v) := by
    ext x
    change x.val ∈ R.f.ker ↔ x.val ∈ P.N W
    rw [← R.inter W,← eq,mem_inf,and_iff_right x.property]
  have normal : ((P.N W).subgroupOf (R.A.groupAt v)).Normal := by rw [← h]; infer_instance
  exact ⟨W,normal,tip,eq,R.A.stabilizer_quotient v _ h⟩

theorem empty_kernel (empty : IsEmpty R.A.nodes) : Function.Injective R.f := by
  have no (W : P.Index) : False := by
    have tip : R.ι (.apex W) ∈ R.A.apex := by rw [R.tips]; exact ⟨W,rfl⟩
    exact empty.false ⟨_,_,tip,rfl⟩
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [R.ker]
  apply eq_bot_iff.mpr
  apply normalClosure_le_normal
  intro x hx
  obtain ⟨W,_⟩ := Set.mem_iUnion.mp hx
  exact (no W).elim

theorem trivial_nodes (full : ∀ W, P.E W = P.N W)
    (v : R.A.nodes) (g : R.Z.G) (fix : g • v.val = v.val) : g = 1 := by
  obtain ⟨W,_,eq⟩ := R.identify v
  have h : g ∈ (R.A.groupAt v).map R.f := by rw [R.A.stabilizer_image]; exact fix
  obtain ⟨x,hx,rfl⟩ := h
  rw [eq,full] at hx
  exact (MonoidHom.mem_ker.mp (show x ∈ R.f.ker by rw [R.ker]; exact P.local_le W hx))

end Realization
end Engel.Cone.Family
