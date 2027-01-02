module

public import Engel.AxisExistence
public import Engel.Restore

@[expose] public section

namespace Engel
open Cone

/-- The unscaled width assertion (11). -/
def Stage.AxisWidth (Y : Stage) : Prop :=
  ∀ g : Y.G, ¬ IsOfFinOrder g → ∀ γ, Y.AxisLine g γ → ∀ x,
    Metric.infDist x (Set.range γ) ≤ Y.disp g x / 2 + 10^20

namespace ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

def Chords : Prop :=
  ∀ x y z, ∀ B : ℝ, 1 ≤ B → dist (A.base x) (A.base y) ≤ B →
    dist x z + dist z y = dist x y → dist (A.base x) (A.base z) ≤ 4*B

/-- Recover the chord bound from the base metric in the cone construction. -/
theorem glued_chords {X : Type} [MetricSpace X] {D : ℝ} (hr : 1 ≤ ρ) (hl : 0 < L)
    (hd : 0 < D) (small : D ≤ 1/1000) (hyp : Hyperbolic X D) (seg : Cone.Segments X)
    {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C) (φ : Y.X → X)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (metric : ∀ x y, dist (A.base x) (A.base y) = baseDistance ρ D F h (φ x) (φ y)) :
    A.Chords := by
  intro x y z B hb move on
  rw [metric] at move ⊢
  rw [scale,scale,scale,← mul_add] at on
  exact base_chords hr hd small hyp seg h hb move (mul_left_cancel₀ hl.ne' on)

theorem radial_near {b : ℝ} (hb : 0 ≤ b) (v : A.V) (ext : A.outside b (A.project v)) :
    ∃ u, dist v (A.base u) ≤ 100*b := by
  rcases A.radial v with ⟨u,e⟩|⟨w,hw,u,e⟩
  · exact ⟨u,by rw [e,dist_self]; positivity⟩
  exact ⟨u,by linarith [A.outside_up ext w hw]⟩

theorem radial_move {b : ℝ} {v : A.V} {u : Y.X} (near : dist v (A.base u) ≤ 100*b)
    {g : Y.G} (small : dist v (g • v) ≤ 10*b) (hb : 0 ≤ b) :
    dist (A.base u) (A.base (g • u)) ≤ 300*b := by
  rw [A.action]
  linarith [dist_triangle (A.base u) v (g • A.base u),dist_triangle v (g • v) (g • A.base u),
    A.iso g v (A.base u),dist_comm v (A.base u)]

theorem contract {x y : Y.X} (hl : 10^20 ≤ L) (small : dist x y ≤ 2*10^20) :
    dist (A.base x) (A.base y) ≤ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
  linarith [A.short x y]

theorem chord_near (hl : 10^20 ≤ L) (ch : A.Chords) (seg : Y.Segments)
    (hyp : Hyperbolic Y.X (10^8)) {u v w : Y.X}
    (move : dist (A.base u) (A.base v) ≤ 300*10^15)
    (turn : gp u v w ≤ 10^20 + 2000*10^8) :
    dist (A.base u) (A.base w) ≤ 1300*10^15 := by
  have path : Chord u v {z | dist u z + dist z v = dist u v} := by
    intro r hr hv
    obtain ⟨z,_,hz,e⟩ := seg u v r hr hv
    exact ⟨z,show dist u z + dist z v = dist u v by linarith,hz,e⟩
  obtain ⟨z,hz,e⟩ := chord_point hyp path w
  have c := ch u v z _ (by norm_num) move hz
  have d := A.contract (x := w) (y := z) hl (by linarith)
  linarith [dist_triangle_right (A.base u) (A.base w) (A.base z)]

theorem near_axis (hl : 10^20 ≤ L) (ch : A.Chords) (seg : Y.Segments)
    (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    {g : Y.G} (inf : ¬IsOfFinOrder g) {γ : ℝ → Y.X} (a : Y.AxisLine g γ)
    {u : Y.X} (move : dist (A.base u) (A.base (g • u)) ≤ 300*10^15) :
    ∃ s, dist (A.base u) (A.base (γ s)) ≤ 1300*10^15 := by
  obtain ⟨s,hs⟩ := a.1.nearest u
  obtain ⟨t,ht,h⟩ := Stage.stable_exists g
  have m := Stage.axis_move hyp (by norm_num) a h ht s
  have l : 2*dist u (γ s) + t - 2*10^20 - 2000*10^8 ≤ Y.disp g u := by
    rcases le_total (1000*(10:ℝ)^8) t with big|small
    · linarith [Stage.long_axis hyp (by norm_num) a h big u]
    linarith [width g inf γ a u]
  refine ⟨s,A.chord_near hl ch seg hyp move ?_⟩
  unfold gp
  unfold Stage.disp at m l
  linarith [dist_triangle (γ s) (g • γ s) (g • u),Y.iso g (γ s) u,dist_comm (γ s) u]

end ConeAction
end Engel
