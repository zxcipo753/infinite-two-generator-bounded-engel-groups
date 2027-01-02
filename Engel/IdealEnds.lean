module

public import Engel.Intrinsic
public import Engel.Axis
public import Engel.Parameters

@[expose] public section

/-! Axis comparison from ideal endpoints. Equality of a ray endpoint
with an orbit endpoint uses divergence of the mixed Gromov products.
Neither invariance of the line nor a bound on its translates is assumed. -/
namespace Engel.Stage
open Cone

variable {Y : Stage} {D : ℝ} {t : Y.G} {γ : ℝ → Y.X}

def SharesEnd (Y : Stage) (γ : ℝ → Y.X) (t : Y.G) (e : ℝ) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, ∃ N : ℕ, ∀ r ≥ R, ∀ n ≥ N,
    B ≤ gp (γ (e*r)) ((t^n) • γ 0) (γ 0)

def AxisLine (Y : Stage) (t : Y.G) (γ : ℝ → Y.X) : Prop :=
  Line γ ∧ Y.SharesEnd γ t 1 ∧ Y.SharesEnd γ t⁻¹ (-1)

theorem controlled_ray (hyp : Hyperbolic Y.X D) (l : Line γ)
    {e : ℝ} (he : |e| = 1) (h : Y.SharesEnd γ t e) (s : ℝ) (hs : 0 ≤ s) :
    Y.disp t (γ (e*s)) ≤ 3*Y.disp t (γ 0) + 4*D := by
  obtain ⟨R,N,hh⟩ := h s
  let r := max R s
  let p := γ (e*s)
  let q := γ (e*r)
  let o := γ 0
  let w := (t^N) • o
  have hsr : s ≤ r := le_max_right _ _
  have a : dist o p = s := by
    rw [dist_comm,l,sub_zero,abs_mul,he,one_mul,abs_of_nonneg hs]
  have b : dist o q = r := by
    rw [dist_comm,l,sub_zero,abs_mul,he,one_mul,abs_of_nonneg (hs.trans hsr)]
  have c : dist p q = r-s := by
    rw [dist_comm,l,← mul_sub,abs_mul,he,one_mul,abs_of_nonneg (sub_nonneg.mpr hsr)]
  have d : s-D ≤ gp p w o := by
    have g : gp p q o = s := by unfold gp; linarith
    have k : s ≤ gp q w o := hh r (le_max_left _ _) N le_rfl
    have j := hyp p w q o
    rw [g,gp_comm w q o,min_eq_left k] at j
    exact j
  have f : dist w (t • w) = Y.disp t o := by
    change dist ((t^N) • o) (t • (t^N) • o) = _
    rw [← mul_smul,← pow_succ',pow_succ,mul_smul,Y.iso]
    rfl
  have m : s-D-Y.disp t o ≤ gp (t • p) w o := by
    unfold gp at d ⊢
    have j : dist (t • o) (t • p) ≤ Y.disp t o + dist o (t • p) := by
      unfold disp; linarith [dist_triangle (t • o) o (t • p),dist_comm o (t • o)]
    rw [Y.iso] at j
    linarith [dist_triangle (t • p) (t • w) w, Y.iso t p w,dist_comm w (t • w)]
  have nonneg : 0 ≤ Y.disp t o := dist_nonneg
  have u : s-D-Y.disp t o-D ≤ gp p (t • p) o :=
    (sub_le_sub_right (le_min (by linarith : s-D-Y.disp t o ≤ gp p w o) m) D).trans
      (hyp p (t • p) w o)
  unfold gp at u
  change dist p (t • p) ≤ 3*Y.disp t o + 4*D
  have hi : dist o (t • p) ≤ Y.disp t o + s := by
    unfold disp
    linarith [dist_triangle o (t • o) (t • p),Y.iso t o p]
  linarith

theorem axis_parallel (hyp : Hyperbolic Y.X D) (axis : Y.AxisLine t γ) :
    ∃ M, ∀ s, Y.disp t (γ s) ≤ M := by
  refine ⟨3*Y.disp t (γ 0) + 4*D,fun s => ?_⟩
  rcases le_total 0 s with hs|hs
  · simpa only [one_mul] using controlled_ray hyp axis.1 (by norm_num) axis.2.1 s hs
  simpa only [neg_one_mul,neg_neg,Y.disp_inv] using
    controlled_ray hyp axis.1 (by norm_num) axis.2.2 (-s) (by linarith)

theorem axis_distance (hyp : Hyperbolic Y.X D) (hd : 0 < D) (hs : D ≤ 1/1000)
    (seg : Cone.Segments Y.X) {ρ b₀ b : ℝ} (hr : 1 ≤ ρ) (hb : 1 ≤ b₀) (small : b ≤ 1)
    {F : Set (Set Y.X)} (h : ∀ C ∈ F, Strong D C)
    (axis : Y.AxisLine t γ)
    (width : ∀ x, Metric.infDist x (Set.range γ) ≤ Y.disp t x / 2 + b)
    (u : Y.X) (move : baseDistance ρ D F h u (t • u) ≤ 300*b₀)
    (p : Y.X) (hp : p ∈ Set.range γ) (near : dist u p = Metric.infDist u (Set.range γ)) :
    baseDistance ρ D F h u p ≤ 1300*b₀ := by
  obtain ⟨s,rfl⟩ := hp
  unfold baseDistance at move ⊢
  rw [glued_base hr (pieces_laws h)] at move ⊢
  apply Cone.axis hr hd hs hyp seg hb small (fun x => t • x) (Y.iso t)
    axis.1 (axis_parallel hyp axis) u move s
  · intro r
    exact near.trans_le (Metric.infDist_le_dist_of_mem ⟨r,rfl⟩)
  exact near.trans_le (width u)

end Engel.Stage

namespace Engel.Parameters
set_option exponentiation.threshold 4096

theorem eps_width (r : ℕ) : 10^20 ≤ (invEps r : ℝ) := by
  have h : 0 < L r := by unfold L; positivity
  exact_mod_cast (show (10:ℕ)^20 ≤ invEps r from
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 20 ≤ 1010)).trans
      (Nat.le_mul_of_pos_right _ h))

end Engel.Parameters

namespace Engel.Stage
open Cone Parameters

/-- Equation (11) in the input distance. In the rescaled action all
distances are divided by L/η, so multiplication by that factor recovers
the original distance, also for distances to a line. -/
def InputWidth (Y : Stage) (k : ℝ) : Prop :=
  ∀ t : Y.G, ¬ IsOfFinOrder t → ∀ γ, Y.AxisLine t γ →
    ∀ x, k * Metric.infDist x (Set.range γ) ≤ k * Y.disp t x / 2 + 10^20

theorem scale_width {Y : Stage} {k : ℝ} (hk : 10^20 ≤ k) (width : Y.InputWidth k)
    {t : Y.G} (ht : ¬ IsOfFinOrder t) {γ} (axis : Y.AxisLine t γ) (x : Y.X) :
    Metric.infDist x (Set.range γ) ≤ Y.disp t x/2 + 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
  linarith [width t ht γ axis x]

/-- Lemma 6.5 for a group acting on the rescaled base. The input
induction hypothesis is used for the old action, never the quotient. -/
theorem axis_upstairs {Y : Stage} {D : ℝ} (hyp : Hyperbolic Y.X D)
    (hd : 0 < D) (hs : D ≤ 1/1000) (seg : Cone.Segments Y.X)
    {F : Set (Set Y.X)} (h : ∀ C ∈ F, Strong D C)
    (width : Y.InputWidth (invEps (10^35))) {t : Y.G} (ht : ¬ IsOfFinOrder t)
    {γ} (axis : Y.AxisLine t γ) (u : Y.X)
    (move : baseDistance (10^35) D F h u (t • u) ≤ 300*10^15)
    (p : Y.X) (hp : p ∈ Set.range γ) (near : dist u p = Metric.infDist u (Set.range γ)) :
    baseDistance (10^35) D F h u p ≤ 1300*10^15 :=
  axis_distance hyp hd hs seg (by norm_num) (by norm_num : (1:ℝ) ≤ 10^15) le_rfl h axis
    (scale_width (eps_width _) width ht axis) u move p hp near

end Engel.Stage
