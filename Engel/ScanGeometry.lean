module

public import Engel.QuarterCells

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

structure Scan (Y : Stage) (γ : ℝ → Y.X) (A D R ρ : ℝ) : Prop where
  ruler : Y.Ruler γ A
  hyp : Hyperbolic Y.X D
  room : 2*D ≤ R
  pos : 0 < R
  bound : ρ ≤ R
  square : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ

def Mirror (Y : Stage) (γ : ℝ → Y.X) (R u d : ℝ) :=
  ∃ g : Y.G, ∀ t, u-d ≤ t → t ≤ u → dist (g • γ t) (γ (2*u-t)) ≤ 30*R

theorem Mark.agree {z : ℝ} (a : Y.Mark γ A R T u s) (b : Y.Mark γ A R T v s)
    (eq : |s| = w) (err : 100*R+100*R ≤ z) :
    Y.Fits (Y.ends γ u w) (Y.ends γ v w) z := by
  have k := (a.2.2.symm.trans b.2.2).relax err
  rw [← eq]
  rcases le_total 0 s with l|l
  · rwa [abs_of_nonneg l]
  rw [abs_of_nonpos l]
  simpa only [ends_flip] using k.flip

theorem Mark.oppose {z : ℝ} (a : Y.Mark γ A R T u s) (b : Y.Mark γ A R T v (-s))
    (eq : |s| = w) (err : 100*R+100*R ≤ z) :
    Y.Fits (Y.ends γ u w) (fun i => Y.ends γ v w (!i)) z := by
  have k := (a.2.2.symm.trans b.2.2).relax err
  rw [ends_flip,← eq]
  rcases le_total 0 s with l|l
  · rwa [abs_of_nonneg l]
  rw [abs_of_nonpos l]
  simpa only [ends_flip] using k.flip

theorem Mark.sites (a : Y.Mark γ A R T u s) (eq : |s| = w) :
    On A (u-w) ∧ On A (u+w) := by
  rw [← eq]
  rcases le_total 0 s with l|l
  · rw [abs_of_nonneg l]; exact ⟨a.1,a.2.1⟩
  rw [abs_of_nonpos l,sub_neg_eq_add,← sub_eq_add_neg]; exact ⟨a.2.1,a.1⟩

theorem Ruler.translate {e a b k : ℝ} {g : Y.G} (r : Y.Ruler γ A) (hyp : Hyperbolic Y.X D)
    (ha : On A a) (hb : On A b) (l : Located γ A e (g • γ a) (a+k))
    (h : Located γ A e (g • γ b) (b+k)) (lo : a ≤ t) (hi : t ≤ b) :
    dist (g • γ t) (γ (t+k)) ≤ e+2*D := by
  obtain ⟨i,j⟩ := l.1
  obtain ⟨p,q⟩ := h.1
  refine r.transport hyp l h ha hb ⟨by linarith [ha.1],by linarith [hb.2]⟩
    ⟨by linarith,by linarith⟩ ?_ ?_ ?_
  · rw [abs_of_nonpos (by linarith : a+k-(t+k) ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ b+k-(t+k)),abs_of_nonpos (by linarith : a+k-(b+k) ≤ 0)]
    ring
  · rw [add_sub_add_right_eq_sub]
  rw [add_sub_add_right_eq_sub]

theorem Cell.repeat_at {a b k : ℝ} (S : Y.Scan γ A D R ρ)
    (p : Y.Cell γ A R U a b) (q : Y.Cell γ A R U (a+k) (b+k))
    (inside : a ≤ t-w ∧ t+w ≤ b ∨ b ≤ t-w ∧ t+w ≤ a) (pw : 0 ≤ w) :
    Y.Fits (Y.ends γ t w) (Y.ends γ (t+k) w) (300*R) := by
  have c := p.2.2.symm.trans q.2.2
  rw [ends_eq,ends_eq,show t+k-w = t-w+k by ring,show t+k+w = t+w+k by ring]
  obtain ⟨g,l,h⟩ := c.two
  apply Fits.both (g := g)
  all_goals
    rcases inside with ⟨_,_⟩|⟨_,_⟩
    · exact (S.ruler.translate S.hyp p.1 p.2.1 ⟨q.1,l⟩ ⟨q.2.1,h⟩
        (by linarith) (by linarith)).trans (by linarith [S.room,S.pos])
    exact (S.ruler.translate S.hyp p.2.1 p.1 ⟨q.2.1,h⟩ ⟨q.1,l⟩
      (by linarith) (by linarith)).trans (by linarith [S.room,S.pos])

theorem Ruler.width (r : Y.Ruler γ A) (m : Y.Mark γ A R T u s) (eq : |s| = w) :
    dist (Y.ends γ u w false) (Y.ends γ u w true) = 2*w := by
  obtain ⟨a,b⟩ := m.sites eq
  rw [ends_eq]
  change dist (γ (u-w)) (γ (u+w)) = _
  rw [r.spacing a b,abs_of_nonpos (by linarith [abs_nonneg s] : u-w-(u+w) ≤ 0)]
  ring

end Engel.Stage
