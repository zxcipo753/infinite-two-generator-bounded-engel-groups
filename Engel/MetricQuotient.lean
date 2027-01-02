module

public import Engel.ConeSegments
public import Engel.BaseControl

@[expose] public section

namespace Engel.Cone
open Real
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]

/-- Two different pairs cannot have the same carrier. If their carrier
had small diameter then both displacement subgroups would be trivial. -/
theorem carrier_injective (P : Set (Subgroup G × Set X)) {b l : ℝ} (gap : b < l)
    (ne : ∀ p ∈ P, p.2.Nonempty)
    (keep : ∀ p ∈ P, ∀ g ∈ p.1, ∀ x ∈ p.2, g • x ∈ p.2)
    (move : ∀ p ∈ P, ∀ g ∈ p.1, g ≠ 1 → ∀ x : X, l ≤ dist x (g • x))
    (overlap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x ∈ p.2 ∩ q.2, ∀ y ∈ p.2 ∩ q.2,
      dist x y ≤ b) : Set.InjOn Prod.snd P := by
  have zero (p) (hp : p ∈ P) (q) (hq : q ∈ P) (e : p.2 = q.2) (d : p ≠ q) : p.1 = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    change g = 1
    by_contra hn
    obtain ⟨x,hx⟩ := ne p hp
    have sm := overlap p hp q hq d
    rw [← e,Set.inter_self] at sm
    exact gap.not_ge ((move p hp g hg hn x).trans (sm x hx _ (keep p hp g hg x hx)))
  intro p hp q hq e
  by_contra d
  exact d (Prod.ext ((zero p hp q hq e d).trans (zero q hq p hp e.symm (Ne.symm d)).symm) e)

variable {Y : Stage} {L ρ D : ℝ} {F : Set (Set X)}

/-- The metric and action conclusions of the quotient construction
apart from global hyperbolicity. J may be the normal closure of all
the local kernels. Its displacement away from the apices is an input. -/
theorem metric_quotient [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    [MulAction Y.G X] (hr : 1 ≤ ρ) (hl : 0 < L) (cover : Y.CompactCover)
    (hd : 0 < D) (small : D ≤ 1/1000) (hyp : Hyperbolic X D) (seg : Segments X)
    (h : ∀ C ∈ F, Strong D C) (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (φ : Y.X → X) (onto : Function.Surjective φ)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (J : Subgroup Y.G) [J.Normal] (domains : Domains h inv J)
    (kernel : ∀ p : Point (pieces D F h) ρ, ∀ t ≥ (0:ℝ),
      (∀ W, t ≤ glued p (.apex W)) → ∀ g ∈ J, g ≠ 1 →
      min (2*t) (ρ/5) ≤ glued p (rotate h inv g p)) :
    ∃ (Z : Stage) (f : Y.G →* Z.G) (A : ConeAction Y Z f L ρ)
      (ι : Point (pieces D F h) ρ ≃ A.V),
      f.ker = J ∧ (∀ u v, dist (ι u) (ι v) = glued u v) ∧
      (∀ g u, ι (rotate h inv g u) = g • ι u) ∧
      (∀ x, A.base x = ι (.base (φ x))) ∧
      A.apex = Set.range (fun W => ι (.apex W)) ∧
      IsCoveringMapOn A.project A.nodesᶜ ∧
      A.project (A.base Y.base) = Z.base ∧ ProperSpace Z.X ∧
      ProperlyDiscontinuousSMul Z.G Z.X ∧ Z.CompactCover ∧ Z.Segments ∧ A.Chords ∧ A.Radii := by
  have iso (g : Y.G) (x y : X) : dist (g • x) (g • y) = dist x y := by
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    apply mul_left_cancel₀ hl.ne'
    rw [← equiv,← equiv,← scale,← scale,Y.iso]
  obtain ⟨Z,f,A,ι,ker,metric,action,base,apex,cov⟩ :=
    construct hr hl h inv iso φ onto scale equiv J kernel
  have d : Domains h inv f.ker := ker.symm ▸ domains
  obtain ⟨proper,disc,compact⟩ :=
    A.proper_cone h inv ι metric action φ onto base hr hl cover scale equiv d
  have segments := A.segments hr seg ι metric
  have chords := A.glued_chords hr hl hd small hyp seg h φ scale
    (fun x y => by rw [base,base,metric]; rfl)
  have radii := A.glued_radii hr hl (by linarith : 8*D ≤ 1) h inv φ onto scale equiv ι
    metric action apex
  let Z' := {Z with base := A.project (A.base Y.base)}
  let A' : ConeAction Y Z' f L ρ :=
    ⟨A.V,A.metric,A.act,A.iso,A.project,A.quotient,A.equiv,A.epi,A.fibers,A.apex,
      A.invariant,A.apart,A.kernel,A.base,A.action,A.rim,A.radial,A.short,A.comparison⟩
  exact ⟨Z',f,A',ι,ker,metric,action,base,apex,cov,rfl,proper,disc,compact,segments,chords,radii⟩

end Engel.Cone
