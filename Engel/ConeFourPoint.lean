module

public import Engel.PolarProduct
public import Engel.ConeFamily

@[expose] public section

namespace Engel.Cone
open Real

/-- The four triples at the preferred basepoint suffice to change
basepoint, at the cost of doubling the error. -/
theorem root_four {a b c d u v δ : ℝ}
    (h₁ : min a b - δ ≤ u) (h₂ : min c d - δ ≤ u)
    (h₃ : min a c - δ ≤ v) (h₄ : min b d - δ ≤ v) :
    min (a+d) (b+c) - 2*δ ≤ u+v := by
  have e := min_le_left (a+d) (b+c)
  have f := min_le_right (a+d) (b+c)
  rw [sub_le_iff_le_add,min_le_iff] at h₁ h₂ h₃ h₄
  rcases h₁ with h|h <;> rcases h₂ with i|i <;>
    rcases h₃ with j|j <;> rcases h₄ with k|k <;> linarith

variable {I : Type} {δ : ℝ}

/-- Four-point comparison for arbitrary heights. It also applies to
different polar names of the apex, since no separation is used. -/
theorem distance_four (d : I → I → ℝ) (r : I → ℝ)
    (sym : ∀ x y, d x y = d y x)
    (atRoot : ∀ x y z, min ((r x+r z-d x z)/2) ((r y+r z-d y z)/2) - δ ≤
      (r x+r y-d x y)/2) (x y z o : I) :
    min ((d o x+d o z-d x z)/2) ((d o y+d o z-d y z)/2) - 2*δ ≤
      (d o x+d o y-d x y)/2 := by
  have a := atRoot x y z
  have b := atRoot x y o
  have c := atRoot z o x
  have f := atRoot z o y
  rw [sym z x,sym o x,add_comm (r z) (r x),add_comm (r o) (r x)] at c
  rw [sym z y,sym o y,add_comm (r z) (r y),add_comm (r o) (r y)] at f
  have e := root_four a b c f
  rw [sym o x,sym o y,sym o z]
  have h := min_le_left ((d x o+d z o-d x z)/2) ((d y o+d z o-d y z)/2)
  have k := min_le_right ((d x o+d z o-d x z)/2) ((d y o+d z o-d y z)/2)
  rw [sub_le_iff_le_add,min_le_iff] at e
  rcases e with t|t <;> linarith

variable {X : Type} [MetricSpace X] {D ρ : ℝ} {S : Set (Piece X D)}

abbrev PolarSite (Y : S) := Y.val.carrier × Set.Ici (0:ℝ)

noncomputable def polarDist (ρ : ℝ) (Y : S) (a b : PolarSite Y) :=
  stepCost ρ Y a.1.val a.2.val b.1.val b.2.val

theorem at_apex (hr : 1 ≤ ρ) (Y : S) (law : LengthLaws Y.val)
    (a b c : PolarSite Y) :
    min ((a.2.val+c.2.val-polarDist ρ Y a c)/2) ((b.2.val+c.2.val-polarDist ρ Y b c)/2) - 3 ≤
      (a.2.val+b.2.val-polarDist ρ Y a b)/2 := by
  have nn (i j : PolarSite Y) : 0 ≤ Y.val.length i.1.val j.1.val :=
    dist_nonneg.trans (Y.val.lower _ i.1.property _ j.1.property)
  have tri := law.tri _ a.1.property _ c.1.property _ b.1.property
  rw [law.symm _ c.1.property _ b.1.property] at tri
  exact polar_product a.2.property b.2.property c.2.property
    (angle_nonneg hr (nn a c)) (min_le_left _ _) (angle_nonneg hr (nn b c)) (min_le_left _ _)
    (angle_nonneg hr (nn a b)) (min_le_left _ _) (angle_triangle hr (nn a c) (nn b c) tri)

/-- The 6-hyperbolicity estimate of Appendix A in a single cone,
including its rim and radius zero. -/
theorem cone_four (hr : 1 ≤ ρ) (Y : S) (law : LengthLaws Y.val)
    (a b c o : PolarSite Y) :
    let d := polarDist ρ Y
    min ((d o a+d o c-d a c)/2) ((d o b+d o c-d b c)/2) - 6 ≤ (d o a+d o b-d a b)/2 := by
  have sym (i j : PolarSite Y) : polarDist ρ Y i j = polarDist ρ Y j i := by
    unfold polarDist stepCost
    rw [law.symm _ i.1.property _ j.1.property,polar_symm]
  simpa only [show (2:ℝ)*3 = 6 by norm_num] using
    distance_four _ (fun i : PolarSite Y => i.2.val) sym (at_apex hr Y law) a b c o

namespace Family
variable {Z : Stage} {L : ℝ} (P : Family Z L ρ)

theorem apex_chart (W : P.Index) (x : P.upstairs.X)
    (near : dist (P.tip W) x ≤ ρ/4) :
    ∃ a : PolarSite W, Coord W a.1.val a.2.val (ρ := ρ) x ∧ a.2.val ≤ ρ/4 := by
  have hr := P.radius
  change glued (ρ := ρ) (.apex W) x ≤ ρ/4 at near
  obtain ⟨u,r,i,_⟩ := apex_ball P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)
    (show glued (ρ := ρ) (.apex W) x < ρ by linarith)
  rw [i.from_apex P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)] at near
  exact ⟨(⟨u,(i.bounds hr).1⟩,⟨r,(i.bounds hr).2.1⟩),i,near⟩

theorem tip_ball (W : P.Index) :
    Hyperbolic (Metric.closedBall (P.tip W) (ρ/4)) 6 := by
  let B := Metric.closedBall (P.tip W) (ρ/4)
  have h (x : B) : dist (P.tip W) x.val ≤ ρ/4 :=
    (dist_comm _ _).trans_le (Metric.mem_closedBall.mp x.property)
  choose f hf using fun x : B => P.apex_chart W x.val (h x)
  have eq (x y : B) : dist x y = polarDist ρ W (f x) (f y) := by
    apply local_cone P.radius (pieces_laws P.strong W) (hf x).1 (hf y).1
    change dist x.val y.val < ρ - (f x).2.val
    linarith [P.radius,(hf x).2,h x,h y,dist_triangle_left x.val y.val (P.tip W),
      dist_comm x.val (P.tip W),dist_comm y.val (P.tip W)]
  intro x y z o
  unfold gp
  rw [eq,eq,eq,eq,eq,eq]
  exact cone_four P.radius W (pieces_laws P.strong W) _ _ _ _

end Family
end Engel.Cone
