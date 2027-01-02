module

public import Engel.Exchange

@[expose] public section

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ : ℝ → Z.X} {a h : Z.G} {v t q : ℝ} {σ : ℤ}

/-- Equation (27) with the sign in the oriented coordinate on the
first line. H₀ is 10^16 at the chosen hyperbolicity constant. -/
def Reversal (Z : Stage) (γ : ℝ → Z.X) (h : Z.G) (v t q : ℝ) (σ : ℤ) : Prop :=
  ∀ u : ℝ, 0 ≤ u → u ≤ q →
    dist (h • γ (v-σ*t-σ*u)) (γ (v+σ*u)) ≤ 100*10^16

theorem Reversal.extend (rev : Z.Reversal γ h v t q σ) (l : Line γ)
    (unit : σ = 1 ∨ σ = -1) (nn : 0 ≤ q) {u : ℝ} (hu : 0 ≤ u) (le : u ≤ q + 4*10^16) :
    dist (h • γ (v-σ*t-σ*u)) (γ (v+σ*u)) ≤ 108*10^16 := by
  by_cases inside : u ≤ q
  · linarith [rev u hu inside]
  have c := rev q nn le_rfl
  have e : dist (h • γ (v-σ*t-σ*u)) (h • γ (v-σ*t-σ*q)) = u-q := by
    rw [Z.iso,l,show v-σ*t-σ*u-(v-σ*t-σ*q) = (σ:ℝ)*(q-u) by ring,abs_mul]
    rcases unit with rfl|rfl <;> norm_num [abs_of_nonpos (by linarith : q-u ≤ 0)]
  have d : dist (γ (v+σ*q)) (γ (v+σ*u)) = u-q := by
    rw [l,show v+σ*q-(v+σ*u) = (σ:ℝ)*(q-u) by ring,abs_mul]
    rcases unit with rfl|rfl <;> norm_num [abs_of_nonpos (by linarith : q-u ≤ 0)]
  apply (dist_triangle _ (h • γ (v-σ*t-σ*q)) _).trans
  linarith [dist_triangle (h • γ (v-σ*t-σ*q)) (γ (v+σ*q)) (γ (v+σ*u))]

theorem translated_exchange (hyp : Hyperbolic Z.X (10^8)) (axis : Z.AxisLine a γ)
    (stable : Z.Stable a t) (i j : ℤ) (u w : ℝ)
    (e : dist (h • γ (u+j*t)) (γ (w-i*t)) ≤ 108*10^16) :
    dist ((a^i*h*a^j) • γ u) (γ w) ≤ 200*10^16 := by
  have b := axis_translation hyp (by norm_num) axis stable j u
  have d := axis_translation hyp (by norm_num) axis stable i (w-i*t)
  rw [sub_add_cancel] at d
  rw [mul_smul,mul_smul]
  apply (dist_triangle _ (a^i • γ (w-i*t)) _).trans
  rw [Z.iso]
  linarith [dist_triangle (h • a^j • γ u) (h • γ (u+j*t)) (γ (w-i*t)),
    Z.iso h (a^j • γ u) (γ (u+j*t))]

theorem Reversal.exchange (rev : Z.Reversal γ h v t q σ) (hyp : Hyperbolic Z.X (10^8))
    (axis : Z.AxisLine a γ) (stable : Z.Stable a t) (unit : σ = 1 ∨ σ = -1)
    (nn : 0 ≤ q) (k : ℤ) (lo : 0 ≤ (k:ℝ)*t) (hi : (k:ℝ)*t ≤ q+4*10^16) :
    Z.Exchanges (a^(-(k*σ))*h*a^(-σ)) (γ v) (γ (v-σ*(k*t))) (200*10^16) := by
  constructor
  · apply translated_exchange hyp axis stable
    push_cast
    convert rev.extend axis.1 unit nn (u := 0) le_rfl (by linarith) using 2 <;> ring_nf
  apply translated_exchange hyp axis stable
  push_cast
  convert rev.extend axis.1 unit nn lo hi using 2 <;> ring_nf

theorem Exchanges.relocate {u w e : ℝ} (move : Z.Exchanges h (γ u) (γ w) e)
    (hyp : Hyperbolic Z.X (10^8)) (axis : Z.AxisLine a γ) (stable : Z.Stable a t)
    (i : ℕ) (s r d : ℝ) (left : |u+i*t-s| ≤ d) (right : |w+i*t-r| ≤ d) :
    Z.Exchanges (a^i*h*(a^i)⁻¹) (γ s) (γ r) (e + 2*(200*10^8 + d)) := by
  have near (b c : ℝ) (cap : |b+i*t-c| ≤ d) :
      dist ((a^i)⁻¹ • γ c) (γ b) ≤ 200*10^8 + d := by
    rw [← Z.iso (a^i),smul_inv_smul,dist_comm]
    apply (dist_triangle _ (γ (b+i*t)) _).trans
    rw [axis.1]
    linarith [nat_translation hyp (by norm_num) axis stable i b]
  have aux (b c j k : ℝ) (p : |b+i*t-j| ≤ d) (q : |c+i*t-k| ≤ d)
      (h' : dist (h • γ b) (γ c) ≤ e) :
      dist ((a^i*h*(a^i)⁻¹) • γ j) (γ k) ≤ e+2*(200*10^8+d) := by
    rw [mul_smul,mul_smul,← Z.iso (a^i)⁻¹,inv_smul_smul]
    apply (dist_triangle _ (h • γ b) _).trans
    rw [Z.iso]
    linarith [near b j p,near c k q,dist_triangle (h • γ b) (γ c) ((a^i)⁻¹ • γ k),
      dist_comm (γ c) ((a^i)⁻¹ • γ k)]
  exact ⟨aux u w s r left right move.1,aux w u r s right left move.2⟩

end Engel.Stage
