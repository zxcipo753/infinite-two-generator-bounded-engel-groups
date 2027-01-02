module

public import Engel.WindowProfile

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

variable {g k : Y.G} {E : Subgroup Y.G}

def Arm (Y : Stage) (γ : ℝ → Y.X) (A R u d : ℝ) (g : Y.G) : Prop :=
  0 ≤ d ∧ 0 ≤ u-d ∧ u+d ≤ A ∧
    ∀ t, u-d ≤ t → t ≤ u → dist (g • γ t) (γ (2*u-t)) ≤ 30*R

theorem Arm.mirror (a : Y.Arm γ A R u d g) : Y.Mirror γ R u d := ⟨g,a.2.2.2⟩

theorem Arm.inside (a : Y.Arm γ A R u d g) : On A u ∧ On A (u+d) := by
  obtain ⟨_,_,_,_⟩ := a
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem Scan.arm (S : Y.Scan γ A D R ρ) (nd : 0 ≤ d) (l : 0 ≤ u-d) (r : u+d ≤ A)
    (a : dist (g • γ (u-d)) (γ (u+d)) ≤ 20*R)
    (b : dist (g • γ u) (γ u) ≤ 20*R) : Y.Arm γ A R u d g := by
  refine ⟨nd,l,r,fun t lo hi => ?_⟩
  refine (S.ruler.transport S.hyp (a := u-d) (b := u) (u := u+d) (v := u)
    ⟨⟨by linarith,r⟩,a⟩ ⟨⟨by linarith,by linarith⟩,b⟩
    ⟨l,by linarith⟩ ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ ?_ ?_ ?_).trans (by linarith [S.pos,S.room])
  · rw [abs_of_nonneg (by linarith : 0 ≤ u+d-(2*u-t)),
      abs_of_nonpos (by linarith : u-(2*u-t) ≤ 0),abs_of_nonneg (by linarith : 0 ≤ u+d-u)]
    ring
  · rw [show u+d-(2*u-t) = -(u-d-t) by ring,abs_neg]
  rw [show u-(2*u-t) = -(u-t) by ring,abs_neg]

theorem Arm.compare (a : Y.Arm γ A R u d g) (b : Y.Arm γ A R v h k)
    (S : Y.Scan γ A D R ρ) (long : d ≤ h) (near : |u-v| ≤ 10^10*R)
    (lo : u-d ≤ t) (hi : t ≤ u) :
    Y.disp (g⁻¹*k) (γ t) ≤ 10^13*R := by
  obtain ⟨dn,dl,dr,i⟩ := a
  obtain ⟨hn,hl,hr,j⟩ := b
  obtain ⟨e,f⟩ := abs_le.mp near
  have left : On A t := ⟨by linarith,by linarith⟩
  have right : On A (2*u-t) := ⟨by linarith,by linarith⟩
  have lt : On A (t+(v-u)) := ⟨by linarith,by linarith⟩
  have rt : On A (2*v-(t+(v-u))) := ⟨by linarith,by linarith⟩
  have m := j (t+(v-u)) (by linarith) (by linarith)
  have x : dist (k • γ t) (k • γ (t+(v-u))) ≤ 10^10*R := by
    rw [Y.iso,S.ruler.spacing left lt]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  have y : dist (γ (2*u-t)) (γ (2*v-(t+(v-u)))) ≤ 10^10*R := by
    rw [S.ruler.spacing right rt]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [disp,mul_smul,← Y.iso g,smul_inv_smul]
  linarith [i t lo hi,S.pos,dist_triangle (g • γ t) (γ (2*u-t)) (k • γ t),
    dist_triangle (γ (2*u-t)) (γ (2*v-(t+(v-u)))) (k • γ t),
    dist_triangle (k • γ t) (k • γ (t+(v-u))) (γ (2*v-(t+(v-u)))),
    dist_comm (γ (2*v-(t+(v-u)))) (k • γ t)]

def Detects (Y : Stage) (γ : ℝ → Y.X) (R u d : ℝ) (E : Subgroup Y.G) :=
  ∀ g, Y.Moves (γ (u-d)) (γ u) (10^13*R) g → g ∈ E

theorem Detects.capture (det : Y.Detects γ R u d E) (a : Y.Arm γ A R u d g)
    (mem : g ∈ E) (b : Y.Arm γ A R v h k) (S : Y.Scan γ A D R ρ)
    (long : d ≤ h) (near : |v-u| ≤ 10^10*R) : k ∈ E := by
  rw [abs_sub_comm] at near
  have t := det _ ⟨a.compare b S long near le_rfl (by linarith [a.1]),
    a.compare b S long near (by linarith [a.1]) le_rfl⟩
  simpa only [mul_inv_cancel_left] using E.mul_mem mem t

end Engel.Stage
