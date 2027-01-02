module

public import Engel.ProjectionGap

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {γ β : ℝ → X} {x y z : X} {u v w D l r : ℝ}

theorem Foot.middle (h : Foot β x u) (k : Foot β y v) (m : Foot β z w)
    (hyp : Hyperbolic X D) (hd : 0 < D) (b : Line β)
    (on : dist x y + dist y z = dist x z) (a : 6*D < |u-v|) (c : 6*D < |v-w|) :
    2*dist y (β v) + |u-v| + |v-w| ≤ |u-w| + 20*D := by
  have e := dist_triangle (β u) (β w) z
  rw [b,dist_comm (β w) z] at e
  linarith [h.separation k hyp hd b a,k.separation m hyp hd b c,dist_triangle x (β u) z]

theorem Foot.order (h : Foot β x u) (k : Foot β y v) (m : Foot β z w)
    (hyp : Hyperbolic X D) (hd : 0 < D) (b : Line β)
    (on : dist x y + dist y z = dist x z) :
    min u w-10*D ≤ v ∧ v ≤ max u w+10*D := by
  have a := min_le_left u w
  have c := min_le_right u w
  have d := le_max_left u w
  have e := le_max_right u w
  by_cases left : |u-v| ≤ 6*D
  · obtain ⟨_,_⟩ := abs_le.mp left
    constructor <;> linarith
  by_cases right : |v-w| ≤ 6*D
  · obtain ⟨_,_⟩ := abs_le.mp right
    constructor <;> linarith
  have s := h.middle k m hyp hd b on (lt_of_not_ge left) (lt_of_not_ge right)
  have nn := dist_nonneg (x := y) (y := β v)
  rcases le_total u w with l|l
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at s
    constructor <;> linarith [le_abs_self (u-v),neg_le_abs (u-v),le_abs_self (v-w),neg_le_abs (v-w)]
  rw [abs_of_nonneg (sub_nonneg.mpr l)] at s
  constructor <;> linarith [le_abs_self (u-v),neg_le_abs (u-v),le_abs_self (v-w),neg_le_abs (v-w)]

theorem Span.deep (p : Span β γ l r) (hyp : Hyperbolic X D) (hd : 0 < D)
    (a : Line γ) (b : Line β) {s : ℝ} (foot : Foot β (γ s) v)
    (lo : l+30*D ≤ v) (hi : v+30*D ≤ r) :
    dist (γ s) (β v) ≤ 10*D := by
  obtain ⟨j,⟨x,hx⟩,hj⟩ := p.left (l+D) (by linarith)
  obtain ⟨k,⟨y,hy⟩,hk⟩ := p.right (r-D) (by linarith)
  have on : dist (γ x) (γ s) + dist (γ s) (γ y) = dist (γ x) (γ y) ∨
      dist (γ s) (γ x) + dist (γ x) (γ y) = dist (γ s) (γ y) ∨
      dist (γ s) (γ y) + dist (γ y) (γ x) = dist (γ s) (γ x) := by
    simp only [show ∀ u v, dist (γ u) (γ v) = |u-v| from a]
    rcases le_total x y with e|e
    · rcases le_total s x with i|i
      · exact Or.inr (Or.inl (by rw [abs_of_nonpos (sub_nonpos.mpr i),abs_of_nonpos (sub_nonpos.mpr e),
          abs_of_nonpos (sub_nonpos.mpr (i.trans e))]; ring))
      rcases le_total s y with j|j
      · exact Or.inl (by rw [abs_of_nonpos (sub_nonpos.mpr i),abs_of_nonpos (sub_nonpos.mpr j),
          abs_of_nonpos (sub_nonpos.mpr e)]; ring)
      exact Or.inr (Or.inr (by rw [abs_of_nonneg (sub_nonneg.mpr j),abs_of_nonneg (sub_nonneg.mpr e),
        abs_of_nonneg (sub_nonneg.mpr (e.trans j))]; ring))
    rcases le_total s y with i|i
    · exact Or.inr (Or.inr (by rw [abs_of_nonpos (sub_nonpos.mpr i),abs_of_nonpos (sub_nonpos.mpr e),
        abs_of_nonpos (sub_nonpos.mpr (i.trans e))]; ring))
    rcases le_total s x with j|j
    · exact Or.inl (by rw [abs_of_nonneg (sub_nonneg.mpr j),abs_of_nonneg (sub_nonneg.mpr i),
        abs_of_nonneg (sub_nonneg.mpr e)]; ring)
    exact Or.inr (Or.inl (by rw [abs_of_nonneg (sub_nonneg.mpr j),abs_of_nonneg (sub_nonneg.mpr e),
      abs_of_nonneg (sub_nonneg.mpr (e.trans j))]; ring))
  rcases on with e|e|e
  · have f := hx.middle foot hy hyp hd b e (by linarith [neg_le_abs (j-v)])
      (by linarith [neg_le_abs (v-k)])
    rw [abs_of_nonpos (by linarith : j-k ≤ 0)] at f
    linarith [neg_le_abs (j-v),neg_le_abs (v-k)]
  · have f := (foot.order hx hy hyp hd b e).1
    rw [min_eq_left (by linarith : v ≤ k)] at f
    linarith
  have f := (foot.order hy hx hyp hd b e).2
  rw [max_eq_left (by linarith : j ≤ v)] at f
  linarith

end Engel.Cone
