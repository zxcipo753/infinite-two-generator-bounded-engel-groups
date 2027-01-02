module

public import Engel.Shifts
public import Engel.Saturation

@[expose] public section

namespace Engel.Stage

variable {Y : Stage} {D d : ℝ} {x y z : Y.X}

theorem Moves.pow {g : Y.G} (m : Y.Moves x y d g) (i : ℕ) :
    Y.Moves x y (i*d) (g^i) := by
  induction i with
  | zero => simp [Moves,disp]
  | succ i ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ⟨(Y.disp_mul _ _ _).trans (add_le_add ih.1 m.1),
      (Y.disp_mul _ _ _).trans (add_le_add ih.2 m.2)⟩

def Middle (D d : ℝ) (n : ℕ) (x y z : Y.X) : Prop :=
  gp x y z ≤ 0 ∧ n*d + 4*d + 20*D ≤ dist x z ∧ n*d + 4*d + 20*D ≤ dist y z

theorem test_moves (hyp : Hyperbolic Y.X D) (hd : 0 < D) (dd : 0 ≤ d)
    {g h : Y.G} (mg : Y.Moves x y d g) (mh : Y.Moves x y d h)
    {i n : ℕ} (hi : i ≤ n) (mid : Middle D d n x y z) :
    Y.disp (orbit (difference g h) g i) z ≤ 22*D := by
  obtain ⟨hz,hx,hy⟩ := mid
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i : ℝ) ≤ n) dd
  have dis (w : Y.X) (hm : Y.disp (g^i) w ≤ i*d)
      (hw : (n:ℝ)*d + 4*d + 20*D ≤ dist w z) : 4*d+20*D ≤ dist w (g^i • z) := by
    unfold disp at hm
    linarith [dist_triangle (g^i • w) w (g^i • z),dist_comm w (g^i • w),Y.iso (g^i) w z]
  have gp' : gp x y (g^i • z) ≤ 2*D := by
    have e := mg.pow i
    have p : gp (g^i • x) (g^i • y) (g^i • z) ≤ 0 := (gp_iso _ _ _ _).trans_le hz
    have far (w : Y.X) (hm : Y.disp (g^i) w ≤ i*d)
        (hw : (n:ℝ)*d + 4*d + 20*D ≤ dist w z) :
        2*D < gp (g^i • w) w (g^i • z) := by
      unfold disp at hm
      unfold gp
      rw [Y.iso,dist_comm (g^i • w) w]
      linarith [dist_comm w z,dist_nonneg (x := g^i • z) (y := w)]
    have b := gp_turn hyp p (show 0+D < gp (g^i • x) x (g^i • z) by linarith [far x e.1 hx])
    linarith [gp_turn hyp b (show 0+D+D < gp (g^i • y) y (g^i • z) by linarith [far y e.2 hy])]
  unfold disp orbit
  rw [← Y.iso (g^i),← mul_smul,← mul_assoc,
    mul_inv_cancel_left,mul_smul]
  exact small_commutator hyp hd dd mg mh gp' (dis x (mg.pow i).1 hx) (dis y (mg.pow i).2 hy)

theorem long_move (hyp : Hyperbolic Y.X D) (hd : 0 < D) (dd : 0 ≤ d)
    {g : Y.G} (mg : Y.Moves x y d g) {n : ℕ} (mid : Middle D d n x y z)
    (large : 100*D < Y.disp g z) : ¬ IsOfFinOrder g := by
  obtain ⟨hz,hx,hy⟩ := mid
  have nn : 0 ≤ (n:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) dd
  have h₁ := moved_product hyp hd mg (z := z) (by linarith) (by linarith) (by linarith)
  have h₂ := abs_le.mp (shift_estimate hyp hd mg (z := z) (by linarith) (by linarith))
  have h₃ := (shifted_twice hyp hd dd mg mg (z := z) (by linarith) (by linarith) (by linarith)).2
  have h₄ := near_chord hyp x y z (g • z) (r := 2*D) (by linarith) (by linarith)
  have h₅ : 2 * Y.disp g z ≤ dist z (g • g • z) + 20*D := by
    unfold disp
    rw [abs_le] at h₃
    rcases le_total (dist x z) (dist x (g • z)) with e | e
    · rw [abs_of_nonpos (by linarith)] at h₄
      linarith [dist_triangle x z (g • g • z)]
    rw [abs_of_nonneg (by linarith)] at h₄
    linarith [dist_triangle x (g • g • z) z,dist_comm z (g • g • z)]
  have hu : gp (g⁻¹ • z) (g • z) z ≤ 10*D := by
    rw [← gp_iso g,smul_inv_smul]
    unfold gp
    rw [Y.iso,dist_comm (g • z) z]
    unfold disp at h₅
    linarith
  intro hf
  have he := orbit_bound hyp hd (stable_zero hf) z (by linarith : 0 ≤ 10*D) hu (by linarith)
  linarith

end Engel.Stage
