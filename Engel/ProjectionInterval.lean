module

public import Engel.NoRestart

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {γ β : ℝ → X} {x y : X} {s t D l r : ℝ}

def Foot (γ : ℝ → X) (x : X) (s : ℝ) : Prop := ∀ t, dist x (γ s) ≤ dist x (γ t)

def feet (γ β : ℝ → X) : Set ℝ := {s | ∃ t, Foot γ (β t) s}

/-- Extremes of the projection coordinates. Neither extreme is required
to be attained. -/
structure Span (γ β : ℝ → X) (l r : ℝ) : Prop where
  bounds : ∀ s ∈ feet γ β, l ≤ s ∧ s ≤ r
  left : ∀ s > l, ∃ u ∈ feet γ β, u < s
  right : ∀ s < r, ∃ u ∈ feet γ β, s < u

theorem Line.foot (a : Line γ) (x : X) : ∃ s, Foot γ x s := by
  obtain ⟨s,e⟩ := a.nearest x
  exact ⟨s,fun t => e.trans_le (Metric.infDist_le_dist_of_mem ⟨t,rfl⟩)⟩

theorem Foot.excess (h : Foot γ x s) (hyp : Hyperbolic X D) (a : Line γ) (t : ℝ) :
    dist x (γ s) + |s-t| ≤ dist x (γ t) + 4*D := by
  have k := closest_product hyp a h t
  unfold gp at k
  rw [a,dist_comm (γ s) x] at k
  linarith

theorem Foot.separation (h : Foot γ x s) (k : Foot γ y t)
    (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) (far : 6*D < |s-t|) :
    dist x (γ s) + |s-t| + dist y (γ t) - 10*D ≤ dist x y := by
  have u := cross_distance hyp x (γ t) (γ s) y
  rw [dist_comm (γ t) y,dist_comm (γ t) (γ s),a,dist_comm (γ s) y] at u
  have p := h.excess hyp a t
  have q := k.excess hyp a s
  rw [abs_sub_comm] at q
  rcases le_total (dist x (γ s) + dist y (γ t)) (dist x y + |s-t|) with e|e
  · rw [max_eq_right e] at u; linarith
  rw [max_eq_left e] at u
  linarith

theorem Foot.lipschitz (h : Foot γ x s) (k : Foot γ y t)
    (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) :
    |s-t| ≤ dist x y + 10*D := by
  rcases le_or_gt |s-t| (6*D) with small|large
  · linarith [dist_nonneg (x := x) (y := y)]
  linarith [h.separation k hyp hd a large,dist_nonneg (x := x) (y := γ s),
    dist_nonneg (x := y) (y := γ t)]

theorem between_feet (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) (b : Line β)
    (hl : l ∈ feet γ β) (hr : r ∈ feet γ β) (lo : l+5*D ≤ s) (hi : s+5*D ≤ r) :
    ∃ u, dist (γ s) (β u) ≤ 4*D := by
  obtain ⟨i,fi⟩ := hl
  obtain ⟨j,fj⟩ := hr
  have p : gp (γ l) (γ r) (γ s) ≤ 0 := by
    unfold gp
    rw [a,a,a,abs_of_nonneg (by linarith : 0 ≤ s-l),abs_of_nonpos (by linarith : s-r ≤ 0),
      abs_of_nonpos (by linarith)]
    linarith
  have f (u v : ℝ) (e : Foot γ (β u) v) (far : 5*D ≤ |v-s|) :
      2*D < gp (γ v) (β u) (γ s) := by
    have z := closest_product hyp a e s
    have w := gp_side (β u) (γ v) (γ s)
    rw [a,gp_comm (β u) (γ v)] at w
    linarith
  have h₁ := f i l fi (by linarith [neg_le_abs (l-s)])
  have h₂ := f j r fj (by linarith [le_abs_self (r-s)])
  have p' := gp_turn hyp (gp_turn hyp p (by linarith : 0+D < gp (γ l) (β i) (γ s)))
    (by linarith : 0+D+D < gp (γ r) (β j) (γ s))
  obtain ⟨_,⟨u,rfl⟩,e⟩ := chord_point hyp (b.chord i j) (γ s)
  exact ⟨u,by linarith⟩

theorem Span.interior (p : Span γ β l r) (hyp : Hyperbolic X D) (hd : 0 < D)
    (a : Line γ) (b : Line β) (lo : l+10*D ≤ s) (hi : s+10*D ≤ r) :
    ∃ u, dist (γ s) (β u) ≤ 4*D := by
  obtain ⟨i,fi,ei⟩ := p.left (s-5*D) (by linarith)
  obtain ⟨j,fj,ej⟩ := p.right (s+5*D) (by linarith)
  exact between_feet hyp hd a b fi fj (by linarith) ej.le

theorem Span.ordered (p : Span γ β l r) (a : Line γ) : l ≤ r := by
  obtain ⟨u,h⟩ := a.foot (β 0)
  have e := p.bounds u ⟨0,h⟩
  exact e.1.trans e.2

theorem span_exists (a : Line γ) (β : ℝ → X) {B : ℝ}
    (cap : ∀ s ∈ feet γ β, ∀ t ∈ feet γ β, t-s ≤ B) :
    ∃ l r, Span γ β l r ∧ r-l ≤ B := by
  obtain ⟨v,hv⟩ := a.foot (β 0)
  have hv' : v ∈ feet γ β := ⟨0,hv⟩
  have ne : (feet γ β).Nonempty := ⟨v,hv'⟩
  have lo : BddBelow (feet γ β) := ⟨v-B,fun u hu => sub_le_comm.mp (cap u hu v hv')⟩
  have hi : BddAbove (feet γ β) := ⟨B+v,fun u hu => sub_le_iff_le_add.mp (cap v hv' u hu)⟩
  refine ⟨sInf (feet γ β),sSup (feet γ β),⟨fun _ h => ⟨csInf_le lo h,le_csSup hi h⟩,
    fun _ e => exists_lt_of_csInf_lt ne e,fun _ e => exists_lt_of_lt_csSup ne e⟩,?_⟩
  apply sub_le_iff_le_add.mpr
  apply csSup_le ne
  intro u hu
  rw [← sub_le_iff_le_add']
  exact le_csInf ne (fun t ht => sub_le_comm.mp (cap t ht u hu))

end Engel.Cone
