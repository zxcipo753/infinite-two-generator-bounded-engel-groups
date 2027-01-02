module

public import Engel.Energy

@[expose] public section

/-! Signed shifts on a long chord, computed from the distances of
the two initial endpoints. All estimates use the four-point inequality. -/
namespace Engel.Stage

variable {Y : Stage} {D d : ℝ} {x y z : Y.X}

def Moves (Y : Stage) (x y : Y.X) (d : ℝ) (g : Y.G) : Prop :=
  Y.disp g x ≤ d ∧ Y.disp g y ≤ d

noncomputable def shift (Y : Stage) (x y : Y.X) (g : Y.G) :=
  dist x (g • x) - 2 * gp x (g • y) (g • x)

theorem gp_nonneg (x y z : Y.X) : 0 ≤ gp x y z := by
  unfold gp
  linarith [dist_triangle x z y,dist_comm z x]

theorem gp_upper (x y z : Y.X) : gp x y z ≤ dist z x := by
  linarith [gp_side y x z,gp_comm x y z,gp_nonneg y z x,dist_comm x z]

theorem moved_product (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {g : Y.G} (m : Y.Moves x y d g) (h : gp x y z ≤ 5*D)
    (a : 2*d + 10*D ≤ dist x z) (b : 2*d + 10*D ≤ dist y z) :
    gp x y (g • z) ≤ gp x y z + 2*D := by
  have q : gp (g • x) (g • y) (g • z) ≤ gp x y z := (gp_iso _ _ _ _).le
  have e : gp x y z + D < gp (g • x) x (g • z) := by
    have he := m.1
    unfold disp at he
    unfold gp
    rw [Y.iso,dist_comm (g • x) x]
    unfold gp at h
    linarith [dist_triangle (g • z) x (g • x),Y.iso g z x,dist_comm x z,dist_nonneg (x := x) (y := g • x)]
  have f : gp x y z + D + D < gp (g • y) y (g • z) := by
    have hf := m.2
    unfold disp at hf
    unfold gp
    rw [Y.iso,dist_comm (g • y) y]
    unfold gp at h
    linarith [dist_triangle (g • z) y (g • y),Y.iso g z y,dist_comm y z,dist_nonneg (x := y) (y := g • y)]
  linarith [gp_turn hyp (gp_turn hyp q e) f]

theorem shift_estimate (hyp : Hyperbolic Y.X D) (hd : 0 < D) {g : Y.G}
    (m : Y.Moves x y d g) (h : gp x y z ≤ 5*D)
    (a : 2*d + 10*D ≤ dist x z) :
    |dist x (g • z) - dist x z - Y.shift x y g| ≤ 2*D := by
  have b : gp (g • z) (g • y) (g • x) > d + D := by
    rw [gp_iso]
    have h₁ := m.1
    have hn : 0 ≤ Y.disp g x := dist_nonneg
    linarith [gp_side y z x,gp_comm z y x,gp_comm x y z,dist_comm x z]
  have c : gp x (g • z) (g • x) ≤ d := by
    apply (gp_upper _ _ _).trans
    rw [dist_comm]
    exact m.1
  have e : gp x (g • y) (g • x) ≤ d := by
    apply (gp_upper _ _ _).trans
    rw [dist_comm]
    exact m.1
  have t := gp_turn hyp (gp_comm x (g • z) (g • x)).ge
    (show gp x (g • z) (g • x) + D < gp (g • z) (g • y) (g • x) by linarith)
  have u := gp_turn hyp (gp_comm x (g • y) (g • x)).ge
    (show gp x (g • y) (g • x) + D < gp (g • y) (g • z) (g • x) by rw [gp_comm (g • y)]; linarith)
  unfold shift
  unfold gp at t u ⊢
  rw [Y.iso g x z] at t u
  rw [abs_le]
  constructor <;> linarith [dist_comm x (g • x)]

theorem near_chord (hyp : Hyperbolic Y.X D) (x y z w : Y.X)
    {r : ℝ} (hz : gp x y z ≤ r) (hw : gp x y w ≤ r) :
    dist z w ≤ |dist x z - dist x w| + 2*r + 2*D := by
  have h := hyp z w y x
  unfold gp at h hz hw
  rcases le_total ((dist x z + dist x y - dist z y) / 2)
      ((dist x w + dist x y - dist w y) / 2) with e|e
  · rw [min_eq_left e] at h
    linarith [dist_comm z x,le_abs_self (dist x w - dist x z),abs_sub_comm (dist x w) (dist x z)]
  rw [min_eq_right e] at h
  linarith [dist_comm w x,le_abs_self (dist x z - dist x w)]

theorem shifted_twice (hyp : Hyperbolic Y.X D) (hd : 0 < D) (dd : 0 ≤ d)
    {g h : Y.G} (mg : Y.Moves x y d g) (mh : Y.Moves x y d h)
    (hz : gp x y z ≤ 2*D) (a : 4*d+20*D ≤ dist x z) (b : 4*d+20*D ≤ dist y z) :
    gp x y (g • h • z) ≤ 6*D ∧
    |dist x (g • h • z) - dist x z - (Y.shift x y g + Y.shift x y h)| ≤ 4*D := by
  have hx : 2*d+10*D ≤ dist x (h • z) := by
    have hh := mh.1
    unfold disp at hh
    linarith [dist_triangle (h • x) x (h • z),dist_comm x (h • x),Y.iso h x z]
  have hy : 2*d+10*D ≤ dist y (h • z) := by
    have hh := mh.2
    unfold disp at hh
    linarith [dist_triangle (h • y) y (h • z),dist_comm y (h • y),Y.iso h y z]
  have hp := moved_product hyp hd mh (z := z) (by linarith) (by linarith) (by linarith)
  constructor
  · linarith [moved_product hyp hd mg (by linarith) hx hy]
  have h₁ := abs_le.mp (shift_estimate hyp hd mh (z := z) (by linarith) (by linarith))
  have h₂ := abs_le.mp (shift_estimate hyp hd mg (by linarith) hx)
  rw [abs_le]
  constructor <;> linarith

def difference (g h : Y.G) := (h*g)⁻¹ * (g*h)

theorem small_commutator (hyp : Hyperbolic Y.X D) (hd : 0 < D) (dd : 0 ≤ d)
    {g h : Y.G} (mg : Y.Moves x y d g) (mh : Y.Moves x y d h)
    (hz : gp x y z ≤ 2*D) (a : 4*d+20*D ≤ dist x z) (b : 4*d+20*D ≤ dist y z) :
    Y.disp (difference g h) z ≤ 22*D := by
  obtain ⟨h₁,h₂⟩ := shifted_twice hyp hd dd mg mh hz a b
  obtain ⟨h₃,h₄⟩ := shifted_twice hyp hd dd mh mg hz a b
  have he : |dist x (h • g • z) - dist x (g • h • z)| ≤ 8*D := by
    rw [abs_le] at h₂ h₄ ⊢
    constructor <;> linarith
  unfold disp difference
  rw [← Y.iso (h*g),← mul_smul,mul_inv_cancel_left,mul_smul,mul_smul]
  linarith [near_chord hyp x y _ _ h₃ h₁]

end Engel.Stage
