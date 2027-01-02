module

public import Engel.Cone

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {D ρ : ℝ}

/-- A line parametrized with unit speed. -/
def Line (γ : ℝ → X) : Prop := ∀ s t, dist (γ s) (γ t) = |s-t|

theorem Line.chord {γ : ℝ → X} (h : Line γ) (s t : ℝ) :
    Chord (γ s) (γ t) (Set.range γ) := by
  intro r hr hr'
  rw [h] at hr'
  rcases le_total s t with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hr'
    refine ⟨γ (s+r),⟨_,rfl⟩,?_,?_⟩
    · rw [h,abs_of_nonpos (by linarith)]; linarith
    rw [h,h,abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr he)] at hr'
  refine ⟨γ (s-r),⟨_,rfl⟩,?_,?_⟩
  · rw [h,abs_of_nonneg (by linarith)]; linarith
  rw [h,h,abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]; linarith

variable {γ η : ℝ → X}

/-- A nearest point gives a small product against either end. -/
theorem closest_product (hyp : Hyperbolic X D) (l : Line γ) {s : ℝ} {o : X}
    (near : ∀ t, dist o (γ s) ≤ dist o (γ t)) (t : ℝ) : gp o (γ t) (γ s) ≤ 2*D := by
  obtain ⟨_,⟨u,rfl⟩,h⟩ := chord_point hyp (l.chord s t) o
  unfold gp at *
  linarith [near u,dist_comm (γ s) o,dist_comm o (γ t)]

/-- Lines at bounded synchronous distance have uniformly close images.
Only the endpoint product at the second centre is needed. -/
theorem remote_product (hyp : Hyperbolic X D) (hd : 0 < D)
    (l : Line γ) (m : Line η) (s : ℝ)
    (parallel : ∃ M, ∀ t, dist (γ t) (η t) ≤ M) :
    ∃ x y, gp (γ x) (γ y) (γ s) = 0 ∧ gp (γ x) (γ y) (η s) ≤ 2*D := by
  obtain ⟨M,hM⟩ := parallel
  have hm : 0 ≤ M := dist_nonneg.trans (hM s)
  let R := 2*M + 10*D
  have hp : 0 < R := by unfold R; linarith
  let x := s-R
  let y := s+R
  have ex : |s-x| = R := by rw [show s-x = R by unfold x; ring,abs_of_pos hp]
  have ey : |s-y| = R := by rw [show s-y = -R by unfold y; ring,abs_neg,abs_of_pos hp]
  have exy : |x-y| = 2*R := by
    rw [show x-y = -(2*R) by unfold x y; ring,abs_neg,abs_of_pos (by linarith)]
  have he (z : ℝ) (hz : |s-z| = R) : 2*D < gp (η z) (γ z) (η s) := by
    have hh := dist_triangle (η s) (γ z) (η z)
    rw [m,hz] at hh
    unfold gp
    rw [m,hz,dist_comm (η z) (γ z)]
    unfold R at *
    linarith [hM z]
  have hg : gp (η x) (η y) (η s) ≤ 0 := by unfold gp; rw [m,m,m,ex,ey,exy]; linarith
  have h₁ := gp_turn hyp hg (show 0+D < gp (η x) (γ x) (η s) by linarith [he x ex])
  refine ⟨x,y,?_,?_⟩
  · unfold gp; rw [l,l,l,ex,ey,exy]; linarith
  linarith [gp_turn hyp h₁ (show 0+D+D < gp (η y) (γ y) (η s) by linarith [he y ey])]

theorem across (hyp : Hyperbolic X D) (hd : 0 < D) (l : Line γ) (m : Line η)
    (parallel : ∃ M, ∀ t, dist (γ t) (η t) ≤ M)
    {s : ℝ} {o : X} (near : ∀ t, dist o (γ s) ≤ dist o (γ t))
    (far : 20*D < dist (γ s) (η s)) : gp o (η s) (γ s) ≤ 3*D := by
  obtain ⟨x,y,ha,hb⟩ := remote_product hyp hd l m s parallel
  have he : 3*D < gp (γ x) (η s) (γ s) ∨ 3*D < gp (γ y) (η s) (γ s) := by
    by_contra! h
    obtain ⟨hx,hy⟩ := h
    unfold gp at *
    linarith [dist_comm (γ x) (η s),dist_comm (γ y) (η s)]
  obtain ⟨t,ht⟩ : ∃ t, 3*D < gp (γ t) (η s) (γ s) :=
    he.elim (fun h => ⟨x,h⟩) (fun h => ⟨y,h⟩)
  have e := closest_product hyp l near t
  rw [gp_comm] at e
  linarith [gp_turn hyp e (show 2*D+D < gp (γ t) (η s) (γ s) by linarith)]

/-- Lemma 6.5. The image of an axis under its translation has the
same two oriented ends, expressed by bounded synchronous distance.
The width assumption is (11) on the input space, rescaled. -/
theorem axis (hr : 1 ≤ ρ) (hd : 0 < D) (hs : D ≤ 1/1000) (hyp : Hyperbolic X D)
    (seg : Segments X) {S : Set (Piece X D)} {b b₀ : ℝ} (hb : 1 ≤ b₀)
    (small : b ≤ 1) (t : X → X) (iso : ∀ x y, dist (t x) (t y) = dist x y)
    (l : Line γ) (ends : ∃ M, ∀ r, dist (γ r) (t (γ r)) ≤ M)
    (o : X) (move : dot S ρ o (t o) ≤ 300*b₀)
    (s : ℝ) (near : ∀ r, dist o (γ s) ≤ dist o (γ r))
    (width : dist o (γ s) ≤ dist o (t o)/2 + b) :
    dot S ρ o (γ s) ≤ 1300*b₀ := by
  have prod : gp o (t o) (γ s) ≤ 2 := by
    by_cases h : 20*D < dist (γ s) (t (γ s))
    · let η := t ∘ γ
      have m : Line η := fun r u => (iso _ _).trans (l r u)
      have rev : ∃ M, ∀ r, dist (η r) (γ r) ≤ M := by
        obtain ⟨M,hm⟩ := ends
        exact ⟨M,fun r => (dist_comm _ _).trans_le (hm r)⟩
      have h₁ := across hyp hd l m ends near h
      have h₂ := across hyp hd m l rev (s := s) (o := t o)
        (fun r => by unfold η; simp only [Function.comp_apply,iso]; exact near r)
        (show 20*D < dist (η s) (γ s) by rw [dist_comm]; exact h)
      have h₃ : 3*D+D < gp (η s) (t o) (γ s) := by
        change 20*D < dist (γ s) (η s) at h
        linarith [gp_side (t o) (γ s) (η s),gp_comm (η s) (t o) (γ s)]
      rw [gp_comm] at h₁
      linarith [gp_turn hyp h₁ h₃]
    unfold gp
    linarith [dist_triangle (γ s) (t (γ s)) (t o),iso (γ s) o,dist_comm (γ s) o]
  obtain ⟨a,h,ha⟩ := choose_chain S ρ o (t o) (show dot S ρ o (t o) < 301*b₀ by linarith)
  linarith [h.bound hr hd hs hyp seg (γ s)]

end Engel.Cone
