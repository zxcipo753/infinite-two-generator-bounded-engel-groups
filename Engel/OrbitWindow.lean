module

public import Engel.TranslationLength
public import Engel.FiniteCenters

@[expose] public section

/-! Small stable length gives a *single* centre for a long initial
window of powers. Maximize displacement less a linear penalty of slope
slightly larger than the stable length, and bisect the winning chord. -/
namespace Engel.Stage
open Filter

variable {Y : Stage} {g : Y.G} {t D : ℝ}

theorem penalized (h : Y.Stable g t) (x : Y.X) {u : ℝ} (hu : t < u) :
    ∃ n : ℕ, ∀ i : ℕ, Y.disp (g^i) x - i*u ≤ Y.disp (g^n) x - n*u := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((h x).eventually (gt_mem_nhds hu))
  let b := fun i : ℕ => Y.disp (g^i) x - i*u
  obtain ⟨n,_,hn⟩ := (Finset.range (N+1)).exists_max_image b (by simp)
  refine ⟨n,fun i => ?_⟩
  by_cases hi : i ≤ N
  · exact hn i (Finset.mem_range.mpr (by omega))
  have p : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
  have e : Y.disp (g^i) x / i < u := hN i (by omega)
  apply le_trans _ (hn 0 (by simp))
  simp only [b,Nat.cast_zero,zero_mul,sub_zero]
  exact le_trans (by linarith [(div_lt_iff₀ p).mp e] : Y.disp (g^i) x - i*u ≤ 0) dist_nonneg

theorem bisector (hyp : Hyperbolic Y.X D) {x y z : Y.X}
    (hx : dist x z = dist x y / 2) (hy : dist y z = dist x y / 2)
    (w : Y.X) (r : ℝ) (a : dist x w ≤ r) (b : dist y w ≤ r) :
    dist z w ≤ r - dist x y / 2 + 2*D := by
  have e := hyp x y w z
  rcases le_total (gp x w z) (gp y w z) with k|k
  · rw [min_eq_left k] at e
    unfold gp at e
    linarith [dist_comm z x,dist_comm z y]
  rw [min_eq_right k] at e
  unfold gp at e
  linarith [dist_comm z x,dist_comm z y]

theorem power_window (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (h : Y.Stable g t) {u : ℝ} (hu : t < u) (pos : 0 ≤ u) (k : ℕ) :
    ∃ z : Y.X, ∀ i ≤ k, Y.disp (g^i) z ≤ k*u + 4*D := by
  let x := Y.base
  obtain ⟨n,hn⟩ := penalized h x hu
  let y := (g^n) • x
  let d := dist x y
  obtain ⟨z,_,hx,hy⟩ := seg x y (d/2) (by unfold d; positivity)
    (by unfold d; linarith [dist_nonneg (x := x) (y := y)])
  have hy' : dist y z = d/2 := by rw [dist_comm,hy]; unfold d; ring
  have upper (j : ℕ) (hj : j ≤ n+k) : dist x ((g^j) • x) ≤ d + k*u := by
    have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj) pos
    rw [Nat.cast_add] at b
    change Y.disp (g^j) x ≤ Y.disp (g^n) x + k*u
    linarith [hn j]
  have control (j : ℕ) (hj : j ≤ n+k) :
      dist z ((g^j) • x) ≤ d/2 + k*u + 2*D := by
    have a : dist y ((g^j) • x) ≤ d + k*u := by
      unfold y
      rcases le_total n j with hnj|hjn
      · rw [show j = n + (j-n) by omega,pow_add,mul_smul,Y.iso]
        exact upper _ (by omega)
      rw [dist_comm,show n = j + (n-j) by omega,pow_add,mul_smul,Y.iso]
      exact upper _ (by omega)
    have e := bisector (Y := Y) hyp hx hy' _ _ (upper j hj) a
    unfold d at *
    linarith
  refine ⟨z,fun i hi => ?_⟩
  have b := control (n+i) (by omega)
  rw [Nat.add_comm,pow_add,mul_smul] at b
  have a := control i (by omega)
  have e := bisector (Y := Y) hyp hx hy' ((g^i)⁻¹ • z) (d/2 + k*u + 2*D)
    (by rw [← Y.iso (g^i),smul_inv_smul,dist_comm]; exact a)
    (by rw [← Y.iso (g^i),smul_inv_smul,dist_comm]; exact b)
  rw [← Y.disp_inv]
  unfold disp d at *
  linarith

end Engel.Stage
