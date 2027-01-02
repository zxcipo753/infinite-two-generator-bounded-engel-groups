module

public import Engel.TreeRepresentatives
public import Engel.HullLayout

@[expose] public section

namespace Engel.Cone.Tree
open Metric
variable {I X : Type} [MetricSpace X] {D e : ℝ} {U V : Set X} {x y : X}

namespace Chart
variable (A : Chart I X)

/-- The union of the closed tree segments between marked terminals. -/
def span (U : Set X) : Set A.Space :=
  {v | ∃ i j, A.endpt i ∈ U ∧ A.endpt j ∈ U ∧
    dist (A.last i) v + dist v (A.last j) = dist (A.last i) (A.last j)}

theorem near_span (hd : 0 < D) (small : D ≤ e) (hu : Strong D U)
    (bound : ∀ {v w x y}, A.Rep v x → A.Rep w y → |dist x y - dist v w| ≤ e)
    {v} (mem : v ∈ A.span U) (vx : A.Rep v x) : infDist x U ≤ 4*e := by
  obtain ⟨i,j,hi,hj,h⟩ := mem
  have a := (abs_le.mp (bound (A.last_rep i) vx)).2
  have b := (abs_le.mp (bound vx (A.last_rep j))).2
  have g := hu.qc _ hi _ hj x
  unfold gp at g
  linarith [A.last_short i j,dist_comm x (A.endpt i)]

set_option exponentiation.threshold 1100 in
theorem intersection {Y : Stage} {L ρ : ℝ} (C : Family Y L ρ) (h : C.Small)
    (B : Chart I C.X) (count : B.pivots.length ≤ 10^60)
    {S T} (s : S ∈ C.F) (t : T ∈ C.F) (ne : S ≠ T)
    {v w} (a : v ∈ B.span S ∩ B.span T) (b : w ∈ B.span S ∩ B.span T) :
    dist v w ≤ 20*(1/10^900) := by
  have small : (1:ℝ)/10^1000 ≤ 1/10^900 := by norm_num
  have k := h.1.trans small
  have f : ∀ {v w x y}, B.Rep v x → B.Rep w y → |dist x y - dist v w| ≤ 1/10^900 :=
    B.numerical C.positive h.1 C.hyp count
  obtain ⟨x,hx⟩ := B.rep_exists C.seg v
  obtain ⟨y,hy⟩ := B.rep_exists C.seg w
  have g := thick_bound (bnd := 1/10^900) (by positivity) C.positive k C.hyp C.seg (C.strong _ s) (C.strong _ t)
    (fun p q i j l m => (h.2.2 S s T t ne p q i j l m).trans small)
    (B.near_span C.positive k (C.strong _ s) f a.1 hx)
    (B.near_span C.positive k (C.strong _ s) f b.1 hy)
    (B.near_span C.positive k (C.strong _ t) f a.2 hx)
    (B.near_span C.positive k (C.strong _ t) f b.2 hy)
  linarith [(abs_le.mp (f hx hy)).1]

end Chart
end Engel.Cone.Tree
