module

public import Engel.RotationKernel

@[expose] public section

namespace Engel.Cone
variable {V T : Type} [MetricSpace V] [MetricSpace T] {D b : ℝ}

/-- Two fixed vertices and one moving vertex suffice for transferring
a four-point inequality. No estimate on the lifted cross diagonal
between the moving vertices is required. -/
theorem hyperbolic_of_joint_lifts (hyp : Hyperbolic V D)
    (π : V → T) (short : ∀ x y, dist (π x) (π y) ≤ dist x y)
    (lift : ∀ o z : T, ∃ u v : V, π u = o ∧ π v = z ∧
      ∀ x : T, ∃ p : V, π p = x ∧ dist u p ≤ dist o x + b ∧ dist v p ≤ dist z x + b) :
    Hyperbolic T (D+3*b/2) := by
  intro x y z o
  obtain ⟨u,v,rfl,rfl,h⟩ := lift o z
  obtain ⟨p,rfl,po,pz⟩ := h x
  obtain ⟨q,rfl,qo,qz⟩ := h y
  have lo (r : V) (hr : dist v r ≤ dist (π v) (π r)+b) :
      gp (π r) (π v) (π u) - b/2 ≤ gp r v u := by
    unfold gp
    rw [dist_comm r v,dist_comm (π r) (π v)]
    linarith [short u r,short u v]
  have m := min_le_min (lo p pz) (lo q qz)
  rw [min_sub_sub_right] at m
  have hi : gp p q u ≤ gp (π p) (π q) (π u) + b := by
    unfold gp; linarith [short p q]
  linarith [hyp p q v u]

namespace Family
variable {Y : Stage} {L ρ : ℝ} (P : Family Y L ρ)

/-- Sufficient upstairs condition on translates. It remains to
obtain simultaneous representatives from the geometry of the family. -/
def JointLifts (b : ℝ) : Prop :=
  ∀ o z : P.V, ∃ g ∈ P.J, ∀ x : P.V, ∃ k ∈ P.J, ∀ j ∈ P.J,
    glued o (rotate P.strong P.inv k x) ≤ glued o (rotate P.strong P.inv j x) + b ∧
    glued (rotate P.strong P.inv g z) (rotate P.strong P.inv k x) ≤
      glued (rotate P.strong P.inv g z) (rotate P.strong P.inv j x) + b

theorem transfer (hyp : Hyperbolic P.upstairs.X D) (joint : P.JointLifts b)
    {Z : Stage} {f : Y.G →* Z.G} (A : ConeAction Y Z f L ρ)
    (ι : P.V ≃ A.V) (ker : f.ker = P.J)
    (metric : ∀ u v, dist (ι u) (ι v) = glued u v)
    (action : ∀ g u, ι (rotate P.strong P.inv g u) = g • ι u) :
    Hyperbolic Z.X (D+3*b/2) := by
  let π : P.upstairs.X → Z.X := fun u => A.project (ι u)
  have onto : Function.Surjective π := A.quotient.onto.comp ι.surjective
  have same (x : P.V) (k : Y.G) (hk : k ∈ P.J) : π (rotate P.strong P.inv k x) = π x := by
    unfold π
    rw [action]
    exact A.quotient.orbit ⟨k,ker.symm ▸ hk⟩ _
  have near (u x p : P.V)
      (sm : ∀ j ∈ P.J, glued u p ≤ glued u (rotate P.strong P.inv j x) + b) :
      glued u p ≤ dist (π u) (π x) + b := by
    apply sub_le_iff_le_add.mp
    apply (A.quotient.lower (ι u) (ι x) _).mpr
    intro j
    change _ ≤ dist (ι u) (j.val • ι x)
    rw [← action,metric]
    exact sub_le_iff_le_add.mpr (sm _ (ker ▸ j.property))
  apply hyperbolic_of_joint_lifts hyp π
    (fun x y => (quotient_short A.quotient (ι x) (ι y)).trans_eq (metric x y))
  intro o z
  obtain ⟨u,rfl⟩ := onto o
  obtain ⟨v,rfl⟩ := onto z
  obtain ⟨g,hg,all⟩ := joint u v
  refine ⟨u,rotate P.strong P.inv g v,rfl,same _ g hg,?_⟩
  intro x
  obtain ⟨w,rfl⟩ := onto x
  obtain ⟨k,hk,h⟩ := all w
  refine ⟨rotate P.strong P.inv k w,same _ k hk,near u w _ (fun j hj => (h j hj).1),?_⟩
  have t := near (rotate P.strong P.inv g v) w (rotate P.strong P.inv k w)
    (fun j hj => (h j hj).2)
  rwa [same v g hg] at t

end Family
end Engel.Cone
