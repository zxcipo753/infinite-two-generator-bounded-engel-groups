module

public import Engel.Exchange
public import Engel.Alignment

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {ρ e a b : ℝ}

/-- Equation (19) for any interval whose endpoints are exchanged. -/
theorem reversal_limit (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ)
    {g : Y.G} {x y : Y.X} (ex : Y.Exchanges g x y e) : dist x y ≤ 3*e+4*ρ := by
  linarith [ex.twice,ex.far,sq g x]

/-- One isometry realizes both endpoint comparisons. -/
def Fits (Y : Stage) (p q : Bool → Y.X) (e : ℝ) : Prop :=
  ∃ g : Y.G, ∀ i, dist (g • p i) (q i) ≤ e

variable {p q r : Bool → Y.X}

theorem Fits.symm (h : Y.Fits p q a) : Y.Fits q p a := by
  obtain ⟨g,k⟩ := h
  refine ⟨g⁻¹,fun i => ?_⟩
  rw [← Y.iso g,smul_inv_smul,dist_comm]
  exact k i

theorem Fits.trans (h : Y.Fits p q a) (k : Y.Fits q r b) : Y.Fits p r (a+b) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨u,hu⟩ := k
  refine ⟨u*g,fun i => ?_⟩
  rw [mul_smul]
  exact (dist_triangle _ (u • q i) _).trans (add_le_add ((Y.iso _ _ _).trans_le (hg i)) (hu i))

theorem Fits.flip (h : Y.Fits p q a) : Y.Fits (fun i => p (!i)) (fun i => q (!i)) a := by
  obtain ⟨g,k⟩ := h
  exact ⟨g,fun i => k (!i)⟩

theorem Fits.conflict (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ)
    (h : Y.Fits p q a) (k : Y.Fits p (fun i => q (!i)) b) :
    dist (p false) (p true) ≤ 3*(b+a)+4*ρ := by
  obtain ⟨g,hg⟩ := k.trans h.flip.symm
  exact reversal_limit sq (g := g) ⟨hg false,hg true⟩

noncomputable def ends (Y : Stage) (γ : ℝ → Y.X) (u w : ℝ) (i : Bool) :=
  γ (u + if i then w else -w)

theorem grid_reflection {γ : ℝ → Y.X} {u x d w : ℝ} (hw : 0 ≤ w)
    (lo : u-d+w ≤ x) (hi : x ≤ u-w)
    (turn : ∃ g : Y.G, ∀ t, u-d ≤ t → t ≤ u → dist (g • γ t) (γ (2*u-t)) ≤ e) :
    Y.Fits (Y.ends γ x w) (fun i => Y.ends γ (2*u-x) w (!i)) e := by
  obtain ⟨g,hg⟩ := turn
  refine ⟨g,fun i => ?_⟩
  cases i <;> simp only [ends,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
  · rw [show 2*u-x+w = 2*u-(x + -w) by ring]
    exact hg _ (by linarith) (by linarith)
  rw [show 2*u-x + -w = 2*u-(x+w) by ring]
  exact hg _ (by linarith) (by linarith)

/-- A turn and a cell repetition give the positive identification.
The odd-grid identification has the opposite orientation. -/
theorem reflected_conflict (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ)
    {p q u v : Bool → Y.X}
    (left : Y.Fits p (fun i => u (!i)) e) (right : Y.Fits q (fun i => v (!i)) e)
    (repeatCell : Y.Fits u v e) (oddTurn : Y.Fits p (fun i => q (!i)) e) :
    dist (p false) (p true) ≤ 3*(4*e)+4*ρ := by
  have t := Fits.conflict sq ((left.trans repeatCell.flip).trans right.symm) oddTurn
  linarith

end Engel.Stage
