module

public import Engel.ConeTheorem
public import Engel.TowerConsequences

@[expose] public section

namespace Engel.Cone.Family
open NC Subgroup
variable {Y : Stage} {u : ℕ} {r : Size} (P : Family Y (Bounds.invEps u) (10^35))

/-- Passage for any filling of the indicated local types. The condition on powers
is imposed directly in the normal closure, before taking the metric quotient. -/
theorem small_passage (geo : Geometry Y) (cls : r.c = Bounds.c u)
    (hist : History r.c r.p Y.G) (initial : Y.DisplacementBound (10^15) (Bounds.A u))
    (width : Y.AxisWidth) (ctrl : Y.FiniteControl)
    (h : P.Small) (eqv : P.Equivariant) (two : Nontrivial P.F)
    (axes : P.Axes) (models : ∀ W, P.Presentation W r) (long : P.LongCosets)
    (kill : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 →
      ∃ m : ℕ, 0 < m ∧ a^m ∈ P.J) :
    ∃ Q : P.Realization, ¬ Group.IsVirtuallyCyclic Q.Z.G ∧ Step r.c r.p Q.f ∧
      History r.c r.p Q.Z.G ∧ (∀ v, Q.A.Compatible v r) ∧
      (∀ (v : Q.A.nodes) (T : Set Q.Z.G), (∀ g ∈ T, g • v.val = v.val) →
        (Old Q.f T ↔ LocalOld Q.f (Q.A.groupAt v) T)) ∧
      (∀ S : Subgroup Q.Z.G, Finite S → ¬ Old Q.f S →
        ∃! v : Q.A.nodes, ∀ g ∈ S, g • v.val = v.val) ∧
      (∀ g : Q.Z.G, ¬ IsOfFinOrder g → ∃ t, Q.Z.Stable g t ∧
        1/((Bounds.invEps u:ℝ)*Bounds.cutoff (10^15)) ≤ t) ∧
      Q.Z.DisplacementBound (10^15) (Bounds.A u) ∧ Q.Z.AxisWidth ∧ Q.Z.FiniteControl ∧
      Q.A.SquareAlternative ∧ ∀ g x, Q.Z.disp g x ≤ Q.Z.disp (g^2) x + 4*10^35 := by
  obtain ⟨Q,_,_⟩ := P.cone_theorem geo eqv h le_rfl
  have := geo.proper
  have := geo.discrete
  have := Q.geom.proper
  have := Q.geom.discrete
  refine ⟨Q,ConeAction.passage Q.A cls hist geo.cover geo.segments geo.hyperbolic initial width ctrl
    Q.geom.cover Q.geom.segments Q.geom.hyperbolic P.positive P.small P.hyp P.seg P.strong two
    P.inv P.φ P.onto P.scale P.equiv Q.ι Q.metric Q.action Q.base Q.tips ?_
    (Q.stabilizers models) (Q.length_floor long) ?_⟩
  · intro W g fix
    apply axes W g
    rw [P.mem_E,← fixes_apex (ρ := (10:ℝ)^35) P.strong P.inv]
    apply Q.ι.injective
    rw [Q.action,fix]
  intro g inf t st le
  obtain ⟨m,pos,e⟩ := kill g inf t st le
  rw [← Q.ker,MonoidHom.mem_ker,map_pow] at e
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,e⟩

end Engel.Cone.Family
