module

public import Engel.ParallelLines

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {γ : ℝ → X}

theorem Line.nearest (l : Line γ) (x : X) :
    ∃ s, dist x (γ s) = Metric.infDist x (Set.range γ) := by
  let r := 2*dist x (γ 0)
  have hr : 0 ≤ r := mul_nonneg (by norm_num) dist_nonneg
  have c : Continuous γ := (Isometry.of_dist_eq (f := γ) fun u v => by
    rw [l,Real.dist_eq]).continuous
  obtain ⟨s,_,h⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show -r ≤ r by linarith))
    (continuous_const.dist c : Continuous (fun t => dist x (γ t))).continuousOn
  refine ⟨s,le_antisymm ?_ (Metric.infDist_le_dist_of_mem ⟨s,rfl⟩)⟩
  apply (Metric.le_infDist (Set.range_nonempty _)).mpr
  rintro _ ⟨t,rfl⟩
  by_cases ht : |t| ≤ r
  · exact h (abs_le.mp ht)
  apply (show dist x (γ s) ≤ dist x (γ 0) from h ⟨by linarith,hr⟩).trans
  have e := dist_triangle (γ t) x (γ 0)
  rw [l,sub_zero,dist_comm (γ t) x] at e
  unfold r at ht
  linarith

end Engel.Cone

namespace Engel.Stage
open Cone Filter
variable {Y : Stage} {D t : ℝ} {g : Y.G} {γ : ℝ → Y.X}

/-- The sign is forced by the positive ideal end. Dividing the error
for n successive translations by n recovers the signed speed. -/
theorem signed_speed (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (a : Y.AxisLine g γ) (stable : Y.Stable g t)
    {k : ℕ} (hk : 0 < k) {b : ℝ}
    (move : ∀ s, dist (g^k • γ s) (γ (s+b)) ≤ 20*D) :
    |k*t-b| ≤ 28*D := by
  obtain ⟨N,hN⟩ := positive_ray a hd
  apply le_of_tendsto ((((stable.pow k) (γ 0)).sub_const b).abs)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with n hn hpos
  obtain ⟨r,hr⟩ := parallel_point hyp hd a.1 (line_image a.1 (g^(k*n))) (parallel_power hyp a _) 0
  have pr := hN (k*n) (hn.trans (Nat.le_mul_of_pos_left _ hk)) r hr
  have d : dist (γ 0) (γ r) = r := by rw [a.1,zero_sub,abs_neg,abs_of_nonneg pr]
  have e := iterate_shift move n
  rw [← pow_mul] at e
  have u := dist_triangle (γ r) (g^(k*n) • γ 0) (γ (n*b))
  rw [a.1,dist_comm (γ r) (g^(k*n) • γ 0)] at u
  have v := abs_le.mp (u.trans (add_le_add hr e))
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hpos
  have err := mul_le_mul_of_nonneg_right nn hd.le
  change |Y.disp ((g^k)^n) (γ 0) / n - b| ≤ _
  rw [← pow_mul,abs_le]
  unfold disp
  have pn : 0 < (n:ℝ) := by linarith
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ pn]
    linarith [dist_triangle (γ 0) (g^(k*n) • γ 0) (γ r)]
  rw [sub_le_iff_le_add,div_le_iff₀ pn]
  linarith [dist_triangle (γ 0) (γ r) (g^(k*n) • γ 0),dist_comm (γ r) (g^(k*n) • γ 0)]

theorem nat_translation (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (a : Y.AxisLine g γ) (stable : Y.Stable g t) (k : ℕ) (s : ℝ) :
    dist (g^k • γ s) (γ (s+k*t)) ≤ 48*D := by
  by_cases zero : k = 0
  · simp [zero,hd.le]
  obtain ⟨b,h⟩ := parallel_shift hyp hd a.1 (line_image a.1 (g^k)) (parallel_power hyp a k)
  have e := signed_speed hyp hd a stable (Nat.pos_of_ne_zero zero) h
  apply (dist_triangle _ (γ (s+b)) _).trans
  rw [a.1,add_sub_add_left_eq_sub,abs_sub_comm]
  linarith [h s]

/-- Equation (4), with an error independent of k and of the basepoint. -/
theorem axis_translation (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (a : Y.AxisLine g γ) (stable : Y.Stable g t) (k : ℤ) (s : ℝ) :
    dist (g^k • γ s) (γ (s+k*t)) ≤ 200*D := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,Int.cast_natCast]
    linarith [nat_translation hyp hd a stable n s]
  | negSucc n =>
    rw [zpow_negSucc,Int.cast_negSucc,Nat.cast_succ,← Y.iso (g^(n+1)),smul_inv_smul,dist_comm]
    have h := nat_translation hyp hd a stable (n+1) (s + -((n:ℝ)+1)*t)
    rw [Nat.cast_succ,show s + -((n:ℝ)+1)*t + (n+1)*t = s by ring] at h
    linarith

theorem axis_move (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (a : Y.AxisLine g γ) (stable : Y.Stable g t) (ht : 0 ≤ t) (s : ℝ) :
    Y.disp g (γ s) ≤ t + 48*D := by
  have h := nat_translation hyp hd a stable 1 s
  rw [pow_one,Nat.cast_one,one_mul] at h
  unfold disp
  apply (dist_triangle _ (γ (s+t)) _).trans
  rw [a.1,show s-(s+t) = -t by ring,abs_neg,abs_of_nonneg ht,dist_comm (γ (s+t)) _]
  linarith

/-- Equation (5). Apply the product bounds at the two translates of
a nearest point, so no choice of equivariant projections is needed. -/
theorem long_axis (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (a : Y.AxisLine g γ) (stable : Y.Stable g t) (long : 1000*D ≤ t) (x : Y.X) :
    2*Metric.infDist x (Set.range γ) + t - 2000*D ≤ Y.disp g x := by
  obtain ⟨s,hs⟩ := a.1.nearest x
  have near (r : ℝ) : dist x (γ s) ≤ dist x (γ r) :=
    hs.trans_le (Metric.infDist_le_dist_of_mem ⟨r,rfl⟩)
  let η := fun r => g • γ r
  have m : Line η := line_image a.1 g
  have p : ∃ M, ∀ r, dist (γ r) (η r) ≤ M := axis_parallel hyp a
  have rev : ∃ M, ∀ r, dist (η r) (γ r) ≤ M := by
    obtain ⟨M,h⟩ := p
    exact ⟨M,fun r => (dist_comm _ _).trans_le (h r)⟩
  have b : t ≤ dist (γ s) (η s) := stable_le stable _
  have far : 20*D < dist (γ s) (η s) := by linarith
  have l := across hyp hd a.1 m p near far
  have r := across hyp hd m a.1 rev (s := s) (o := g • x)
    (fun u => by unfold η; rw [Y.iso,Y.iso]; exact near u)
    (by rw [dist_comm]; exact far)
  have h : 3*D+D < gp (η s) (g • x) (γ s) := by
    linarith [gp_side (g • x) (γ s) (η s),gp_comm (η s) (g • x) (γ s)]
  rw [gp_comm] at l
  have z := gp_turn hyp l h
  have e : dist (η s) (g • x) = dist x (γ s) := (Y.iso _ _ _).trans (dist_comm _ _)
  unfold gp at r z
  unfold disp
  linarith [dist_comm (η s) (γ s),dist_comm (γ s) x,dist_comm (g • x) (γ s)]

end Engel.Stage
