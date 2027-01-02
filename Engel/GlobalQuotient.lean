module

public import Engel.JointRepresentatives
public import Engel.GeometricFillings

@[expose] public section

namespace Engel.Cone.Family
open Stage Subgroup
variable {Y : Stage} {D L ρ : ℝ} (P : Family Y L ρ)

theorem side_cuts (hd : 0 < D) (o : P.upstairs.X) : Rotors.Wind.CutsFrom o D := by
  intro x t lo hi
  obtain ⟨a,w,ha⟩ := exists_lt_of_csInf_lt
    (connected P.radius (pieces_laws P.strong) (pieces_nonempty P.strong) o x)
    (show glued o x < glued o x + D/2 by linarith)
  obtain ⟨z,hz,e⟩ := Walk.cut P.radius P.seg w lo (hi.trans (Walk.upper P.radius w))
    (by linarith : 0 < D/2)
  exact ⟨z,hz,show glued z x ≤ glued o x - t + D by linarith⟩

/-- Simultaneous representatives follow from the upstairs bound.
No compactness of metric balls upstairs is needed. -/
theorem joint_lifts (eqv : P.Equivariant) (hd : 0 < D) (small : 10000*D < ρ)
    (hyp : Hyperbolic P.upstairs.X D) : P.JointLifts (100*D) := by
  let R := P.rotors eqv hd small hyp
  have start : R.Origin := by
    change ∀ a ∈ Set.range P.tip, 100*D ≤ dist a P.upstairs.base
    rintro _ ⟨W,rfl⟩
    have h := height_bound P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)
      (ρ := ρ) (.apex W) (.base (P.φ Y.base)) W
    simp only [height,ite_true,sub_zero] at h
    exact (by linarith : 100*D ≤ ρ).trans h
  apply Rotors.joint_representatives (Y := P.upstairs) (R := R) (S := ⋃ W, (P.N W : Set Y.G)) start (P.side_cuts hd)
  · intro k m
    obtain ⟨W,h⟩ := Set.mem_iUnion.mp m
    exact ⟨_,⟨W,rfl⟩,show k ∈ P.centered (P.tip W) by rwa [P.centered_tip]⟩
  change ∀ a ∈ Set.range P.tip, P.centered a ≤ P.J
  rintro _ ⟨W,rfl⟩
  rw [P.centered_tip]; exact P.local_le W

/-- Global comparison on the actual metric quotient, uniformly in
the radius and the number of cone orbits. -/
theorem quotient_hyperbolic (eqv : P.Equivariant) (hd : 0 < D) (small : 10000*D < ρ)
    (hyp : Hyperbolic P.upstairs.X D)
    {Z : Stage} {f : Y.G →* Z.G} (A : ConeAction Y Z f L ρ)
    (ι : P.V ≃ A.V) (ker : f.ker = P.J)
    (metric : ∀ u v, dist (ι u) (ι v) = glued u v)
    (action : ∀ g u, ι (rotate P.strong P.inv g u) = g • ι u) :
    Hyperbolic Z.X (151*D) := by
  rw [show 151*D = D+3*(100*D)/2 by ring]
  exact P.transfer hyp (P.joint_lifts eqv hd small hyp) A ι ker metric action

theorem cone_quotient (geo : Geometry Y) (eqv : P.Equivariant) (hd : 0 < D)
    (small : 10000*D < ρ) (budget : 151*D ≤ 10^8)
    (hyp : Hyperbolic P.upstairs.X D) :
    ∃ R : P.Realization, Hyperbolic R.Z.X (151*D) ∧
      ∀ p : P.V, ∀ t, (∀ W, t ≤ glued p (.apex W)) →
        ∀ g ∈ P.J, g ≠ 1 → min (2*t) (ρ/5) ≤ glued p (rotate P.strong P.inv g p) := by
  have dev := P.development eqv hd small hyp
  obtain ⟨R⟩ := realize geo dev (P.joint_lifts eqv hd small hyp) (by linarith)
  exact ⟨R,P.quotient_hyperbolic eqv hd small hyp R.A R.ι R.ker R.metric R.action,
    dev.displacement⟩

end Engel.Cone.Family
