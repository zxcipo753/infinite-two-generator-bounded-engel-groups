module

public import Engel.ReversalOrder

@[expose] public section

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ β : ℝ → Z.X} {t v l r m n : ℝ} {h : Z.G} {σ : ℤ}

theorem reversal_anchor (hyp : Hyperbolic Z.X (10^8)) (a : Line γ)
    (axis : Z.AxisLine h β) (st : Z.Stable h t) (unit : σ = 1 ∨ σ = -1)
    (len : 0 ≤ r-l) (near : |(r-l)-t| ≤ 10^16+1000*10^8)
    (matchγ : ∀ u : ℝ, 0 ≤ u → u ≤ r-l → dist (γ (v-σ*u)) (β (r-u)) ≤ 10000*10^8) :
    dist (h • γ (v-σ*t)) (γ v) ≤ 3*10^16 := by
  have e := matchγ 0 le_rfl len
  rw [mul_zero,sub_zero,sub_zero] at e
  have f := matchγ (r-l) len le_rfl
  rw [sub_sub_cancel] at f
  have g := axis_translation hyp (by norm_num) axis st 1 l
  rw [zpow_one,Int.cast_one,one_mul] at g
  have sig : |(σ:ℝ)| = 1 := by rcases unit with rfl|rfl <;> norm_num
  have x := dist_triangle (γ (v-σ*t)) (γ (v-σ*(r-l))) (β l)
  rw [a,show v-σ*t-(v-σ*(r-l)) = (σ:ℝ)*((r-l)-t) by ring,abs_mul,sig,one_mul] at x
  have y := dist_triangle (h • γ (v-σ*t)) (h • β l) (β (l+t))
  rw [Z.iso] at y
  have z := dist_triangle (γ v) (β r) (β (l+t))
  rw [axis.1,show r-(l+t) = r-l-t by ring] at z
  linarith [dist_triangle_right (h • γ (v-σ*t)) (γ v) (β (l+t))]

theorem reversal_coordinates (hyp : Hyperbolic Z.X (10^8)) (a : Line γ)
    (axis : Z.AxisLine h β) (st : Z.Stable h t) (unit : σ = 1 ∨ σ = -1)
    (q : Span β γ l r) (len : 4*10^16 ≤ r-l) (near : |(r-l)-t| ≤ 10^16+1000*10^8)
    (matchγ : ∀ u : ℝ, 0 ≤ u → u ≤ r-l → dist (γ (v-σ*u)) (β (r-u)) ≤ 10000*10^8)
    {s y : ℝ} (pair : dist (γ s) (h • γ y) ≤ 14*10^8) :
    -(4*10^16) ≤ σ*(s-v) ∧ σ*(y-(v-σ*t)) ≤ 6*10^16 := by
  obtain ⟨u,hu⟩ := axis.1.foot (γ s)
  obtain ⟨j,hj⟩ := axis.1.foot (γ y)
  obtain ⟨w,hw⟩ := axis.1.foot (h • γ y)
  have g := (abs_le.mp (hu.lipschitz hw hyp (by norm_num) axis.1)).1
  have k := (abs_le.mp (shifted_foot hyp (by norm_num) axis st hj hw).1).1
  have b := (q.bounds u ⟨s,hu⟩).2
  have c := (q.bounds j ⟨y,hj⟩).1
  have f := (abs_le.mp near).2
  constructor
  · apply ray_order (r := r) hyp a axis.1 unit hu (by linarith)
    · simpa using matchγ 0 le_rfl (by linarith)
    exact matchγ _ (by norm_num) len
  have e := ray_order_left (l := l) (v := v-σ*(r-l)) hyp a axis.1 unit hj (by linarith)
    (by simpa only [sub_sub_cancel] using matchγ (r-l) (by linarith) le_rfl)
    (by
      rw [show v-σ*(r-l)+σ*(4*10^16) = v-σ*(r-l-4*10^16) by ring,
        show l+4*10^16 = r-(r-l-4*10^16) by ring]
      exact matchγ _ (by linarith) (by linarith))
  have d := (abs_le.mp near).1
  rcases unit with rfl|rfl <;> norm_num at e ⊢ <;> linarith

theorem coordinate_sum {x y : ℝ} (lo : -(4*10^16) ≤ x) (hi : y ≤ 6*10^16)
    (a : |x| ≤ |y|+4*10^16) (b : |y| ≤ |x|+4*10^16) :
    |x+y| ≤ 16*10^16 := by
  rw [abs_le]
  rcases le_total x 0 with e|e
  · rw [abs_of_nonpos e] at b
    constructor <;> linarith [neg_le_abs y]
  rcases le_total y 0 with f|f
  · rw [abs_of_nonneg e,abs_of_nonpos f] at a b
    constructor <;> linarith
  rw [abs_of_nonneg e,abs_of_nonneg f] at a
  constructor <;> linarith

end Engel.Stage
