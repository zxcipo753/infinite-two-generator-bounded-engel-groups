module

public import Engel.Reflection

@[expose] public section

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ β : ℝ → Z.X} {t v l r m n : ℝ} {h : Z.G} {σ : ℤ}

theorem negative_match (a : Line γ) (long : 10^24 ≤ n-m)
    {d e : ℝ} (length : 10^24 ≤ e-d)
    (reflected : ∀ s, m ≤ s → s ≤ n → dist (h • γ (2*v-σ*t-s)) (γ s) ≤ 20*10^16)
    (positive : ∀ u : ℝ, 0 ≤ u → u ≤ e-d →
      dist (γ (n-u)) (h • γ (e-u)) ≤ 10000*10^8) : False := by
  have near (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 10^24) :
      |2*v-σ*t-(n-u)-(e-u)| ≤ 21*10^16 := by
    have k := reflected (n-u) (by linarith) (by linarith)
    have b := dist_triangle (h • γ (2*v-σ*t-(n-u))) (γ (n-u)) (h • γ (e-u))
    rw [Z.iso,a] at b
    linarith [positive u lo (by linarith)]
  linarith [(abs_le.mp (near 0 le_rfl (by norm_num))).1,
    (abs_le.mp (near _ (by norm_num) le_rfl)).2]

/-- The reversal estimate, the next endpoint and the sign of every
subsequent matching in the coordinates of the translated line. -/
theorem projection_reversal (hyp : Hyperbolic Z.X (10^8)) (a : Line γ)
    (axis : Z.AxisLine h β) (st : Z.Stable h t) (long : 10^25 ≤ t)
    {i j : ℝ} (p : Span γ β i j) (q : Span β γ l r)
    (central : |j-i-t| ≤ 10^16) (unit : σ = 1 ∨ σ = -1)
    (matchγ : ∀ u : ℝ, 0 ≤ u → u ≤ r-l → dist (γ (v-σ*u)) (β (r-u)) ≤ 10000*10^8)
    (next : Span γ (fun s => h • γ s) m n) (large : t-10^16 ≤ n-m) :
    Z.Reversal γ h v t (n-m) σ ∧ (σ = -1 → |m-(v-(n-m))| ≤ 10*10^16) ∧
    ∀ d e, Span (fun s => h • γ s) γ d e →
      ¬ (∀ u : ℝ, 0 ≤ u → u ≤ e-d → dist (γ (n-u)) (h • γ (e-u)) ≤ 10000*10^8) := by
  have near : |(r-l)-t| ≤ 10^16+1000*10^8 := by
    obtain ⟨x,y⟩ := abs_le.mp (q.difference p hyp (by norm_num) axis.1 a)
    obtain ⟨c,b⟩ := abs_le.mp central
    rw [abs_le]
    constructor <;> linarith
  have len : 4*10^16 ≤ r-l := by linarith [(abs_le.mp near).1]
  have pts := reflected_interval hyp a axis st unit q len near matchγ next (by linarith)
  have anchor := reversal_anchor hyp a axis st unit (by linarith) near matchγ
  have start := signed_start hyp a next unit anchor (fun s x y => (pts s x y).1)
  have refl := fun s x y => (pts s x y).2
  refine ⟨reflection_extend a start refl,?_,?_⟩
  · intro sig
    rcases start with ⟨e,_⟩|⟨_,f⟩
    · omega
    rw [show m-(v-(n-m)) = n-v by ring]
    linarith
  intro d e span
  have len' := next.compare span hyp (by norm_num) a (move_line h a)
  exact negative_match a (by linarith) (by linarith) refl

end Engel.Stage
