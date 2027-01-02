module

public import Engel.MetricQuotient
public import Engel.PieceStabilizer

@[expose] public section

namespace Engel.Cone
open Real
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    {δ ρ : ℝ} {F : Set (Set X)} {h : ∀ C ∈ F, Strong δ C}
    (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F)

/-- A full half-turn on the ball of radius ρ/4. The lower bound is in
the ambient metric of the base, before passing to intrinsic distances. -/
theorem exact_rotation (hr : 1 ≤ ρ) (W : pieces δ F h) (g : G)
    (fix : (g • ·) '' W.val.carrier = W.val.carrier)
    (move : ∀ x : X, π*sinh ρ ≤ dist x (g • x))
    (p : Point (pieces δ F h) ρ) (near : glued (.apex W) p ≤ ρ/4) :
    glued p (rotate h inv g p) = 2*glued (.apex W) p := by
  obtain ⟨x,r,i,_⟩ := apex_ball hr (pieces_laws h) (pieces_nonempty h)
    (show glued (.apex W) p < ρ by linarith)
  have j := i.rotate h inv g
  have e : translate h inv g W = W := piece_ext h fix
  rw [e] at j
  have a := i.from_apex hr (pieces_laws h) (pieces_nonempty h)
  rw [a] at near ⊢
  have b : π * sinh ρ ≤ W.val.length x (g • x) :=
    (move x).trans (W.val.lower _ (i.bounds hr).1 _ (j.bounds hr).1)
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have c : stepCost ρ W x r (g • x) r = 2*r := by
    have rp := (i.bounds hr).2.1
    rw [stepCost,angle,min_eq_left ((le_div_iff₀ hs).mpr b),polar,cos_pi,mul_neg_one,
      sub_neg_eq_add,← cosh_add,arcosh_cosh (by linarith),two_mul]
  have bound := (Walk.arc .start i j).upper hr
  rw [zero_add,c] at bound
  exact (local_cone hr (pieces_laws h W) i j (by linarith)).trans c

/-- Use an approximate cut of a path in the cone-off. No geodesic
or local compactness of the upstairs space is needed. -/
theorem almost_radial (hr : 1 ≤ ρ) (seg : Segments X)
    (p v : Point (pieces δ F h) ρ) (far : ρ/4 ≤ glued v p) :
    ∃ x, glued v x ≤ ρ/4 ∧ glued x p ≤ glued v p - ρ/4 + ρ/100 := by
  obtain ⟨a,w,ha⟩ := exists_lt_of_csInf_lt (connected hr (pieces_laws h) (pieces_nonempty h) v p)
    (show glued v p < glued v p + ρ/200 by linarith)
  obtain ⟨x,hx,hy⟩ := Walk.cut hr seg w (by linarith : 0 ≤ ρ/4) (far.trans (Walk.upper hr w))
    (by linarith : 0 < ρ/200)
  exact ⟨x,hx,by linarith⟩

/-- Propagation of a half-turn to all distances in a hyperbolic
length space, using two four-point comparisons. -/
theorem far_rotation {V : Type} [MetricSpace V] {D : ℝ}
    (hr : 1 ≤ ρ) (small : 100*D ≤ ρ) (hyp : Hyperbolic V D)
    (f : V → V) (iso : ∀ x y, dist (f x) (f y) = dist x y)
    (p x v : V) (fixed : f v = v) (turn : dist x (f x) = 2*dist v x)
    (cut : dist x p ≤ dist v p - ρ/4 + ρ/100) :
    ρ/5 ≤ dist p (f p) := by
  have eq (z) : dist v (f z) = dist v z := by simpa only [fixed] using iso v z
  have hx : gp x (f x) v = 0 := by unfold gp; rw [eq,turn]; ring
  have bound : ρ/5 ≤ gp x p v := by
    unfold gp; linarith [dist_triangle v x p]
  have bound' : ρ/5 ≤ gp (f x) (f p) v := by
    unfold gp; rw [eq,eq,iso]; exact bound
  have a := gp_turn hyp hx.le (by linarith : 0+D < gp x p v)
  have b := gp_turn hyp a (by linarith : 0+D+D < gp (f x) (f p) v)
  unfold gp at b
  rw [eq] at b
  linarith [dist_nonneg (x := x) (y := p)]

theorem rotation_bound (hr : 1 ≤ ρ) (seg : Segments X)
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)
    {D : ℝ} (small : 100*D ≤ ρ)
    (hyp : letI := coneOff hr h; Hyperbolic (Point (pieces δ F h) ρ) D)
    (W : pieces δ F h) (g : G)
    (fix : (g • ·) '' W.val.carrier = W.val.carrier)
    (move : ∀ x : X, π*sinh ρ ≤ dist x (g • x))
    (p : Point (pieces δ F h) ρ) :
    min (2*glued (.apex W) p) (ρ/5) ≤ glued p (rotate h inv g p) := by
  rcases le_total (glued (.apex W) p) (ρ/4) with near|far
  · rw [exact_rotation inv hr W g fix move p near]
    exact min_le_left _ _
  obtain ⟨x,hx,cut⟩ := almost_radial hr seg p (.apex W) far
  let := coneOff hr h
  exact (min_le_right _ _).trans (far_rotation hr small hyp (rotate h inv g)
    (rotate_iso h inv iso hr g) p x (.apex W) ((fixes_apex h inv W g).mpr fix)
    (exact_rotation inv hr W g fix move x hx) cut)

end Engel.Cone
