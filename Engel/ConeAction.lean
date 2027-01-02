module

public import Engel.ConeScale
public import Engel.Ball
public import Engel.NewElements
public import Engel.Straight

@[expose] public section

/-! Passing from the metric conclusions of the cone theorem to the
exterior estimates. Y is measured before rescaling. The factor L is the
reciprocal scale. The two distance inequalities on the base include L. -/
namespace Engel
open Subgroup Real

structure ConeAction (Y Z : Stage) (f : Y.G →* Z.G) (L ρ : ℝ) where
  V : Type
  metric : MetricSpace V
  act : MulAction Y.G V
  iso : ∀ g : Y.G, ∀ v w : V, dist (g • v) (g • w) = dist v w
  project : V → Z.X
  quotient : Cone.QuotientMetric f.ker V Z.X project
  equiv : ∀ g v, project (g • v) = f g • project v
  epi : Function.Surjective f
  fibers : ∀ v w, project v = project w → ∃ k, f k = 1 ∧ k • v = w
  apex : Set V
  invariant : ∀ g : Y.G, ∀ v ∈ apex, g • v ∈ apex
  apart : ∀ v ∈ apex, ∀ w ∈ apex, v ≠ w → 2*ρ ≤ dist v w
  kernel : ∀ v : V, ∀ t ≥ (0:ℝ), (∀ w ∈ apex, t ≤ dist v w) →
    ∀ k, f k = 1 → k ≠ 1 → min (2*t) (ρ/5) ≤ dist v (k • v)
  base : Y.X → V
  action : ∀ g : Y.G, ∀ x : Y.X, base (g • x) = g • base x
  rim : ∀ x, ∀ v ∈ apex, ρ ≤ dist (base x) v
  radial : ∀ v : V, (∃ x, base x = v) ∨
    ∃ w ∈ apex, ∃ x, dist v w + dist v (base x) = ρ
  short : ∀ x y, L * dist (base x) (base y) ≤ dist x y
  comparison : ∀ x y, dist (base x) (base y) < 2*ρ →
    dist x y ≤ L * (π * sinh (dist (base x) (base y)/2))

attribute [instance] ConeAction.metric ConeAction.act

namespace ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

def nodes := A.project '' A.apex

def outside (b : ℝ) (z : Z.X) : Prop := ∀ w : A.nodes, ρ-100*b ≤ dist z w.val

theorem preserved (g : Z.G) (z : Z.X) (hz : z ∈ A.nodes) : g • z ∈ A.nodes := by
  obtain ⟨v,hv,rfl⟩ := hz
  obtain ⟨a,rfl⟩ := A.epi g
  exact ⟨_,A.invariant a v hv,A.equiv a v⟩

theorem separated (v w : A.nodes) (ne : v ≠ w) : 2*ρ ≤ dist v.val w.val := by
  obtain ⟨x,hx,e⟩ := v.property
  obtain ⟨y,hy,t⟩ := w.property
  rw [← e,← t]
  apply (A.quotient.lower x y _).mpr
  intro k
  apply A.apart x hx _ (A.invariant k.val y hy)
  intro eq
  apply ne
  exact Subtype.ext (e.symm.trans ((congrArg A.project eq).trans ((A.quotient.orbit k y).trans t)))

theorem base_exterior (b : ℝ) (hb : 0 ≤ b) (x : Y.X) : A.outside b (A.project (A.base x)) := by
  intro w
  obtain ⟨v,hv,e⟩ := w.property
  rw [← e]
  apply (A.quotient.lower _ _ _).mpr
  exact fun k => le_trans (by linarith : ρ-100*b ≤ ρ) (A.rim x _ (A.invariant k.val v hv))

theorem outside_up {v : A.V} {b : ℝ} (ext : A.outside b (A.project v))
    (w : A.V) (hw : w ∈ A.apex) : ρ-100*b ≤ dist v w :=
  (ext ⟨_,w,hw,rfl⟩).trans (Cone.quotient_short A.quotient v w)

theorem outside_gap {v : A.V} {b : ℝ} (hb : 0 ≤ b) (big : 1000*b ≤ ρ)
    (ext : A.outside b (A.project v)) (k : Y.G) (eq : f k = 1) (ne : k ≠ 1) :
    200*b ≤ dist v (k • v) :=
  le_trans (le_min (by linarith) (by linarith))
    (A.kernel v (ρ-100*b) (by linarith) (A.outside_up ext) k eq ne)

theorem neighborhood {v : A.V} {b : ℝ} (hb : 0 ≤ b) (big : 1000*b ≤ ρ)
    (ext : A.outside b (A.project v)) {y : Z.X} (hy : dist (A.project v) y ≤ 10*b) :
    ∃ w : A.V, A.project w = y ∧ dist v w = dist (A.project v) y := by
  have gap (k : f.ker) (ne : k ≠ 1) : 4*(10*b) ≤ dist v (k • v) :=
    le_trans (by linarith : 4*(10*b) ≤ 200*b)
      (A.outside_gap hb big ext k.val k.property (fun h => ne (Subtype.ext h)))
  obtain ⟨w,hw,d⟩ := Cone.local_onto A.quotient gap ((dist_comm _ _).trans_le hy)
  exact ⟨w,hw,by rw [dist_comm,d,dist_comm]⟩

theorem inside [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    {b : ℝ} (hb : 0 < b) {z : Z.X} (inside : ¬A.outside b z) :
    ∃ F : Subgroup Z.G, Finite F ∧ ∀ a, Z.disp a z ≤ 10*b → a ∈ F := by
  unfold outside at inside
  push Not at inside
  obtain ⟨v,hv⟩ := inside
  let F := MulAction.stabilizer Z.G v.val
  have fin : Finite F := ((Stage.finite_movers v.val 0).subset
    (show (F : Set Z.G) ⊆ _ from fun a ha => by
      change dist v.val (a • v.val) ≤ 0
      rw [show a • v.val = v.val from ha,dist_self])).to_subtype
  refine ⟨F,fin,fun a ha => ?_⟩
  change a • v.val = v.val
  by_contra ne
  have d := A.separated (⟨_,A.preserved a _ v.property⟩ : A.nodes) v
    (fun h => ne (congrArg Subtype.val h))
  change 2*ρ ≤ dist (a • v.val) v.val at d
  unfold Stage.disp at ha
  linarith [dist_triangle (a • v.val) (a • z) v.val,dist_triangle (a • z) z v.val,
    Z.iso a v.val z,dist_comm z (a • z),dist_comm z v.val]

theorem radial_estimate (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    (v : A.V) (ext : A.outside b (A.project v)) :
    ∃ u : Y.X, ∀ g : Y.G, dist v (g • v) ≤ 10*b → Y.disp g u ≤ L*Bounds.cutoff b := by
  have near : ∃ u, dist v (A.base u) ≤ 100*b := by
    rcases A.radial v with ⟨x,e⟩|⟨w,hw,x,t⟩
    · exact ⟨x,by rw [e,dist_self]; positivity⟩
    exact ⟨x,by linarith [A.outside_up ext w hw]⟩
  obtain ⟨u,hu⟩ := near
  refine ⟨u,fun g h => ?_⟩
  have d : dist (A.base u) (A.base (g • u)) ≤ 210*b := by
    rw [A.action]
    linarith [dist_triangle (A.base u) v (g • A.base u),
      dist_triangle v (g • v) (g • A.base u),A.iso g v (A.base u),dist_comm v (A.base u)]
  have pos : 0 < (b:ℝ) := by positivity
  apply (A.comparison _ _ (by linarith : dist (A.base u) (A.base (g • u)) < 2*ρ)).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (sinh_le_sinh.mpr (by linarith : dist (A.base u) (A.base (g • u))/2 ≤ 105*b))
    pi_pos.le).trans (Bounds.radial_cap b hb)) hl.le

end ConeAction
end Engel
