module

public import Engel.ReversalAnchor

@[expose] public section

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ β : ℝ → Z.X} {t v l r m n : ℝ} {h : Z.G} {σ : ℤ}

theorem reflected_interval (hyp : Hyperbolic Z.X (10^8)) (a : Line γ)
    (axis : Z.AxisLine h β) (st : Z.Stable h t) (unit : σ = 1 ∨ σ = -1)
    (q : Span β γ l r) (len : 4*10^16 ≤ r-l) (near : |(r-l)-t| ≤ 10^16+1000*10^8)
    (matchγ : ∀ u : ℝ, 0 ≤ u → u ≤ r-l → dist (γ (v-σ*u)) (β (r-u)) ≤ 10000*10^8)
    (next : Span γ (fun s => h • γ s) m n) (long : 20*10^8 ≤ n-m)
    (s : ℝ) (lo : m ≤ s) (hi : s ≤ n) :
    -(4*10^16) ≤ σ*(s-v) ∧ dist (h • γ (2*v-σ*t-s)) (γ s) ≤ 20*10^16 := by
  obtain ⟨y,pair⟩ := next.mate hyp (by norm_num) a (move_line h a) long lo hi
  change dist (γ s) (h • γ y) ≤ _ at pair
  obtain ⟨x,z⟩ := reversal_coordinates hyp a axis st unit q len near matchγ pair
  have anchor := reversal_anchor hyp a axis st unit (by linarith) near matchγ
  have e := dist_triangle (γ s) (h • γ y) (γ v)
  have f := dist_triangle (h • γ y) (γ s) (h • γ (v-σ*t))
  have c := dist_triangle (h • γ y) (h • γ (v-σ*t)) (γ v)
  have d := dist_triangle_right (γ s) (h • γ (v-σ*t)) (γ v)
  rw [a] at e d
  rw [Z.iso,a,dist_comm (h • γ y) (γ s)] at f
  rw [Z.iso,a] at c
  have sig : |(σ:ℝ)| = 1 := by rcases unit with rfl|rfl <;> norm_num
  have sum := coordinate_sum x z
    (by rw [abs_mul,abs_mul,sig]; linarith)
    (by rw [abs_mul,abs_mul,sig]; linarith)
  rw [← mul_add,abs_mul,sig,one_mul,show s-v+(y-(v-σ*t)) = -(2*v-σ*t-s-y) by ring,
    abs_neg] at sum
  refine ⟨x,(dist_triangle_right _ _ (h • γ y)).trans ?_⟩
  rw [Z.iso,a]
  linarith

theorem signed_start (hyp : Hyperbolic Z.X (10^8)) (a : Line γ)
    (next : Span γ (fun s => h • γ s) m n) (unit : σ = 1 ∨ σ = -1)
    (anchor : dist (h • γ (v-σ*t)) (γ v) ≤ 3*10^16)
    (ray : ∀ s, m ≤ s → s ≤ n → -(4*10^16) ≤ σ*(s-v)) :
    (σ = 1 ∧ |m-v| ≤ 5*10^16) ∨ (σ = -1 ∧ |n-v| ≤ 5*10^16) := by
  obtain ⟨u,hu⟩ := a.foot (h • γ (v-σ*t))
  have b := next.bounds u ⟨v-σ*t,hu⟩
  have near := abs_le.mp (show |u-v| ≤ 4*10^16 by
    linarith [hu.excess hyp a v,dist_nonneg (x := h • γ (v-σ*t)) (y := γ u)])
  rcases unit with rfl|rfl
  · have x := ray m le_rfl (next.ordered a)
    norm_num at x
    exact Or.inl ⟨rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have x := ray n (next.ordered a) le_rfl
  norm_num at x
  exact Or.inr ⟨rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem reflection_extend (a : Line γ)
    (start : (σ = 1 ∧ |m-v| ≤ 5*10^16) ∨ (σ = -1 ∧ |n-v| ≤ 5*10^16))
    (reflected : ∀ s, m ≤ s → s ≤ n → dist (h • γ (2*v-σ*t-s)) (γ s) ≤ 20*10^16) :
    Z.Reversal γ h v t (n-m) σ := by
  intro u lo hi
  have found : ∃ s, m ≤ s ∧ s ≤ n ∧ |s-(v+σ*u)| ≤ 5*10^16 := by
    rcases start with ⟨rfl,p⟩|⟨rfl,p⟩
    · refine ⟨m+u,by linarith,by linarith,?_⟩
      simpa only [Int.cast_one,one_mul,add_sub_add_right_eq_sub] using p
    refine ⟨n-u,by linarith,by linarith,?_⟩
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg,sub_sub_sub_cancel_right] using p
  obtain ⟨s,x,y,p⟩ := found
  have e := dist_triangle (h • γ (v-σ*t-σ*u)) (h • γ (2*v-σ*t-s)) (γ s)
  rw [Z.iso,a,show v-σ*t-σ*u-(2*v-σ*t-s) = s-(v+σ*u) by ring] at e
  apply (dist_triangle _ (γ s) _).trans
  rw [a]
  linarith [reflected s x y]

end Engel.Stage
