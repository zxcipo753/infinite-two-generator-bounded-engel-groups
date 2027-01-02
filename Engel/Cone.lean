module

public import Engel.Paths
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! The cone-off metric restricted to the base. A chain pays ordinary
distance on the base and the hyperbolic cone formula on each piece.
There is no bound on the number of arbitrarily cheap cone steps. -/
namespace Engel.Cone
open Real

noncomputable def cost (ρ u : ℝ) :=
  2 * arsinh (sinh ρ * sin (min π (u / sinh ρ) / 2))

variable {ρ u v D : ℝ}

theorem formula (ρ u : ℝ) :
    sinh (cost ρ u / 2) = sinh ρ * sin (min π (u / sinh ρ) / 2) := by
  rw [cost,mul_div_cancel_left₀ _ (two_ne_zero (α := ℝ)),sinh_arsinh]

theorem cost_nonneg (hr : 1 ≤ ρ) (hu : 0 ≤ u) : 0 ≤ cost ρ u := by
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have hm := min_le_left π (u / sinh ρ)
  have ht := sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ min π (u / sinh ρ) / 2 by positivity) (by linarith [pi_pos])
  exact mul_nonneg (by norm_num) (arsinh_nonneg_iff.mpr (mul_nonneg hs.le ht))

theorem cost_mono (hr : 1 ≤ ρ) (hu : 0 ≤ u) (h : u ≤ v) : cost ρ u ≤ cost ρ v := by
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
  apply arsinh_le_arsinh.mpr
  apply mul_le_mul_of_nonneg_left _ hs.le
  apply sin_le_sin_of_le_of_le_pi_div_two
  · exact le_trans (by linarith [pi_pos] : -(π / 2) ≤ 0) (by positivity)
  · exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  exact div_le_div_of_nonneg_right (min_le_min_left _ (div_le_div_of_nonneg_right h hs.le))
    (by norm_num)

theorem small_sinh (x : ℝ) (hx : 0 ≤ x) (hb : x ≤ 1/10) : sinh (x/2) ≤ 3*x/4 := by
  rw [sinh_eq]
  have he := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |x/2| ≤ 1 by rw [abs_of_nonneg (by linarith : 0 ≤ x/2)]; linarith))).2
  nlinarith [Real.add_one_le_exp (-(x/2))]

theorem cheap (hr : 1 ≤ ρ) (hu : 0 ≤ u) (h : cost ρ u ≤ 1/10) : u ≤ 3 * cost ρ u := by
  have hc := cost_nonneg hr hu
  have he := small_sinh _ hc h
  rw [formula] at he
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have hm : u / sinh ρ ≤ π := by
    by_contra! hn
    rw [min_eq_left hn.le,sin_pi_div_two,mul_one] at he
    linarith [Real.self_le_sinh_iff.mpr (show 0 ≤ ρ by linarith)]
  rw [min_eq_right hm] at he
  have hs' := mul_le_sin (show 0 ≤ u / sinh ρ / 2 by positivity) (by linarith)
  have h₁ : u / sinh ρ / 4 ≤ sin (u / sinh ρ / 2) := by
    have := mul_le_mul_of_nonneg_right
      (show (1:ℝ)/2 ≤ 2 / π from (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four]))
      (show 0 ≤ u / sinh ρ / 2 by positivity)
    linarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
  rw [← mul_div_assoc,mul_div_cancel₀ _ hs.ne'] at h₂
  linarith

variable {X : Type} [MetricSpace X]

/-- Only the metric inequalities of strong quasiconvexity are needed.
Taking intrinsic distance for length gives the cone on the piece. -/
structure Piece (X : Type) [MetricSpace X] (D : ℝ) where
  carrier : Set X
  length : X → X → ℝ
  lower : ∀ x ∈ carrier, ∀ y ∈ carrier, dist x y ≤ length x y
  upper : ∀ x ∈ carrier, ∀ y ∈ carrier, length x y ≤ dist x y + 8*D
  qc : ∀ x ∈ carrier, ∀ y ∈ carrier, ∀ z : X, ∀ ε : ℝ, 0 < ε →
    ∃ w ∈ carrier, dist z w ≤ gp x y z + 2*D + ε

inductive Chain (S : Set (Piece X D)) (ρ : ℝ) (o : X) : X → ℝ → Prop where
  | start : Chain S ρ o o 0
  | base {a x} (h : Chain S ρ o x a) (y : X) : Chain S ρ o y (a + dist x y)
  | cone {a x y} (h : Chain S ρ o x a) {Y : Piece X D}
      (f : Y ∈ S) (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) :
      Chain S ρ o y (a + cost ρ (Y.length x y))

noncomputable def dot (S : Set (Piece X D)) (ρ : ℝ) (o y : X) :=
  sInf {a | Chain S ρ o y a}

variable {S : Set (Piece X D)} {o x y w : X} {a : ℝ}

theorem Chain.nonneg (h : Chain S ρ o y a) (hr : 1 ≤ ρ) : 0 ≤ a := by
  induction h with
  | start => exact le_rfl
  | base _ _ ih => exact add_nonneg ih dist_nonneg
  | @cone _ _ _ _ Y _ hx hy ih =>
    exact add_nonneg ih (cost_nonneg hr (dist_nonneg.trans (Y.lower _ hx _ hy)))

theorem dot_le (h : Chain S ρ o y a) (hr : 1 ≤ ρ) : dot S ρ o y ≤ a :=
  csInf_le ⟨0,fun _ h' => Chain.nonneg h' hr⟩ h

theorem choose_chain (S : Set (Piece X D)) (ρ : ℝ) (o y : X) {b : ℝ}
    (h : dot S ρ o y < b) : ∃ a, Chain S ρ o y a ∧ a < b :=
  exists_lt_of_csInf_lt (show {a | Chain S ρ o y a}.Nonempty from
    ⟨_,Chain.base .start y⟩) h

def Segments (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, Chord x y {z | dist x z + dist z y = dist x y}

theorem cone_step (hr : 1 ≤ ρ) (hd : 0 < D) (hyp : Hyperbolic X D)
    (seg : Segments X) (h : Chain S ρ o x a) {Y : Piece X D}
    (f : Y ∈ S) (hx : x ∈ Y.carrier) (hy : y ∈ Y.carrier) (w : X) :
    dot S ρ o w ≤ a + cost ρ (Y.length x y) + gp x y w + 16*D := by
  obtain ⟨z,hz,hw⟩ := chord_point hyp (seg x y) w
  change dist x z + dist z y = dist x y at hz
  by_cases near : dist z y ≤ 11*D
  · have he := dot_le ((h.cone f hx hy).base w) hr
    linarith [dist_triangle y z w,dist_comm w z,dist_comm z y]
  obtain ⟨q,hq,hzq⟩ := Y.qc _ hx _ hy z D hd
  have hzero : gp x y z = 0 := by unfold gp; rw [dist_comm z x]; linarith
  have hl : Y.length x q ≤ Y.length x y := by
    linarith [Y.upper _ hx _ hq,Y.lower _ hx _ hy,dist_triangle x z q]
  have he := cost_mono hr (dist_nonneg.trans (Y.lower _ hx _ hq)) hl
  have hu := dot_le ((h.cone f hx hq).base w) hr
  linarith [dist_triangle q z w,dist_comm q z,dist_comm z w]

theorem gp_change (o x y w : X) : gp o x w ≤ gp o y w + dist x y := by
  unfold gp
  linarith [dist_triangle w y x,dist_triangle o x y,dist_comm y x]

/-- Induct with the product at the query point as an additive allowance.
Cheap steps change that product by at most three times their cost.
Only a long step must pay for a hyperbolicity error. -/
theorem Chain.bound (h : Chain S ρ o y a) (hr : 1 ≤ ρ) (hd : 0 < D)
    (hs : D ≤ 1/1000) (hyp : Hyperbolic X D) (seg : Segments X) (w : X) :
    dot S ρ o w ≤ 3*a + gp o y w := by
  induction h with
  | start =>
    have e := dot_le (S := S) (o := o) (Chain.base .start w) hr
    unfold gp
    rw [dist_self,dist_comm w o]
    linarith
  | @base a x h y ih => linarith [gp_change o x y w,dist_nonneg (x := x) (y := y)]
  | @cone a x y h Y f hx hy ih =>
    have hp := dist_nonneg.trans (Y.lower _ hx _ hy)
    by_cases low : cost ρ (Y.length x y) ≤ 1/10
    · linarith [gp_change o x y w,cheap hr hp low,Y.lower _ hx _ hy]
    have he := hyp o y x w
    rcases le_total (gp o x w) (gp y x w) with h₁|h₁
    · rw [min_eq_left h₁] at he
      linarith
    rw [min_eq_right h₁,gp_comm y x w] at he
    linarith [cone_step hr hd hyp seg h f hx hy w,h.nonneg hr]

/-- Lemma 6.4 with a factor of three. The statement holds for any
triangle equality, with no positive lower threshold on B. -/
theorem chords (hr : 1 ≤ ρ) (hd : 0 < D) (hs : D ≤ 1/1000) (hyp : Hyperbolic X D)
    (seg : Segments X) (S : Set (Piece X D)) (o y w : X)
    (hw : dist o w + dist w y = dist o y) :
    dot S ρ o w ≤ 3 * dot S ρ o y := by
  by_contra! he
  obtain ⟨a,h,ha⟩ := choose_chain S ρ o y (show dot S ρ o y < dot S ρ o w / 3 by linarith)
  have hh := h.bound hr hd hs hyp seg w
  unfold gp at hh
  linarith [dist_comm w o]

theorem four_bound (hr : 1 ≤ ρ) (hd : 0 < D) (hs : D ≤ 1/1000) (hyp : Hyperbolic X D)
    (seg : Segments X) {B : ℝ} (hb : 1 ≤ B) (hy : dot S ρ o y ≤ B)
    (hw : dist o w + dist w y = dist o y) : dot S ρ o w ≤ 4 * B := by
  linarith [chords hr hd hs hyp seg S o y w hw]

/-- The displacement inequalities used in Lemma 6.5 suffice even
without specifying the axis. Here y = tu, q is the projection and
b is the width error after rescaling. -/
theorem axis_estimate (hr : 1 ≤ ρ) (hd : 0 < D) (hs : D ≤ 1/1000) (hyp : Hyperbolic X D)
    (seg : Segments X) {b b₀ τ : ℝ} (hb : 1 ≤ b₀) (hsmall : b + 1100*D ≤ 1)
    (move : dot S ρ o y ≤ 300*b₀) (q : X)
    (lo : 2*dist o q + τ - 2*b - 2000*D ≤ dist o y)
    (hi : dist q y ≤ dist o q + τ + 200*D) :
    dot S ρ o q ≤ 1300*b₀ := by
  obtain ⟨a,h,ha⟩ := choose_chain S ρ o y (show dot S ρ o y < 301*b₀ by linarith)
  have e := h.bound hr hd hs hyp seg q
  unfold gp at e
  linarith [dist_comm q o]

end Engel.Cone
