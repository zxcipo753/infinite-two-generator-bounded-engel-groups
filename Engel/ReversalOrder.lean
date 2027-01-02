module

public import Engel.SpanDecay

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {γ β : ℝ → X} {v s u l r : ℝ} {σ : ℤ}

theorem foot_close (a : Line β) {x : X} (p : Foot β x u)
    (d : dist x (β r) ≤ 10000*10^8) : |u-r| ≤ 20000*10^8 := by
  rw [← a]
  linarith [dist_triangle_left (β u) (β r) x,p r]

theorem ray_order (hyp : Hyperbolic X (10^8)) (a : Line γ) (b : Line β)
    (unit : σ = 1 ∨ σ = -1) (foot : Foot β (γ s) u)
    (near : r-2*10^16 ≤ u) (atEnd : dist (γ v) (β r) ≤ 10000*10^8)
    (inward : dist (γ (v-σ*(4*10^16))) (β (r-4*10^16)) ≤ 10000*10^8) :
    -(4*10^16) ≤ σ*(s-v) := by
  by_contra! far
  let w := v-(σ:ℝ)*(4*10^16)
  have on : dist (γ s) (γ w) + dist (γ w) (γ v) = dist (γ s) (γ v) := by
    unfold w
    rw [a,a,a]
    rcases unit with rfl|rfl <;> norm_num at far ⊢
    · rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      ring
    rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
    ring
  obtain ⟨j,hj⟩ := b.foot (γ w)
  obtain ⟨k,hk⟩ := b.foot (γ v)
  have low := (abs_le.mp (foot_close b hk atEnd)).1
  have hi := (abs_le.mp (foot_close b hj inward)).2
  have e := (foot.order hj hk hyp (by norm_num) b on).1
  rcases le_total u k with f|f
  · rw [min_eq_left f] at e; linarith
  rw [min_eq_right f] at e; linarith

theorem ray_order_left (hyp : Hyperbolic X (10^8)) (a : Line γ) (b : Line β)
    (unit : σ = 1 ∨ σ = -1) (foot : Foot β (γ s) u)
    (near : u ≤ l+2*10^16) (atEnd : dist (γ v) (β l) ≤ 10000*10^8)
    (inward : dist (γ (v+σ*(4*10^16))) (β (l+4*10^16)) ≤ 10000*10^8) :
    σ*(s-v) ≤ 4*10^16 := by
  have b' : Line (fun z => β (-z)) := by
    intro i j
    rw [b,neg_sub_neg,abs_sub_comm]
  have f : Foot (fun z => β (-z)) (γ s) (-u) := by
    intro t
    simpa only [neg_neg] using foot (-t)
  have e := ray_order (r := -l) (v := v) hyp a b' (σ := -σ) (by
    rcases unit with rfl|rfl <;> norm_num) f (by linarith)
    (by simpa only [neg_neg] using atEnd)
    (by simpa only [Int.cast_neg,neg_mul,sub_neg_eq_add,neg_sub,
      add_comm (4*10^16 : ℝ)] using inward)
  rw [Int.cast_neg,neg_mul] at e
  linarith

end Engel.Cone
