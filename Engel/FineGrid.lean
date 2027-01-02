module

public import Engel.CoarseGrid

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

set_option maxHeartbeats 1100000 in
theorem Mirror.refine_grid (M : Y.Mirror γ R u d) (S : Y.Scan γ A D R ρ)
    (inside : On A u ∧ On A (u+d))
    (p : Y.Triptych γ A R o h (10^13*R))
    (size : 10^22*R ≤ h) (long : 4*h ≤ d) (g : NearGrid o h u R) :
    |u-o| ≤ 10^10*R ∨ |u-(o+4*h)| ≤ 10^10*R ∨
      |u-(o+2*h)| ≤ 10^10*R ∧ d ≤ 4*h + 10^15*R := by
  obtain ⟨T,U,t,sg,a,b,c⟩ := p
  have pos := S.pos
  have w : 0 ≤ 10^13*R := by linarith
  rcases g with e|e|e|e|e|e|e|e|e <;> obtain ⟨l,r⟩ := abs_le.mp e
  · left; apply abs_le.mpr; constructor <;> linarith
  · exfalso
    rcases sg with rfl|rfl
    · refine M.excludes S inside a.m4 b.m6
        (by rw [abs_neg,abs_of_nonneg w])
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
    · refine M.excludes S inside a.m6 b.m4
        (by rw [abs_neg,abs_of_nonneg w])
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
  · exfalso
    refine M.excludes S inside a.m6 b.m6
      (by rw [abs_neg,abs_of_nonneg w])
      (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
    apply abs_le.mpr; constructor <;> linarith
  · exfalso
    rcases sg with rfl|rfl
    · refine M.excludes S inside b.m2 b.m4
        (abs_of_nonneg w)
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
    · simp only [neg_neg] at a c
      refine M.excludes S inside a.m4 c.m2
        (abs_of_nonneg w)
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
  · right; right
    refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
    by_contra! more
    have et : |-t| = 10^13*R := by
      rcases sg with rfl|rfl <;> simp only [abs_neg,abs_of_nonneg w]
    refine M.excludes S inside a.m4 c.m4
      (et)
      (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
    apply abs_le.mpr; constructor <;> linarith
  · exfalso
    rcases sg with rfl|rfl
    · refine M.excludes S inside a.m6 c.m4
        (by rw [abs_neg,abs_of_nonneg w])
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
    · refine M.excludes S inside b.m4 b.m6
        (by rw [abs_neg,abs_of_nonneg w])
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
  · exfalso
    refine M.excludes S inside b.m2 c.m2
      (abs_of_nonneg w)
      (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
    apply abs_le.mpr; constructor <;> linarith
  · exfalso
    rcases sg with rfl|rfl
    · refine M.excludes S inside b.m4 c.m2
        (abs_of_nonneg w)
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
    · simp only [neg_neg] at a c
      refine M.excludes S inside b.m2 c.m4
        (abs_of_nonneg w)
        (e := 4*(10^9*R)) (by linarith) (by linarith) (by linarith) ?_
      apply abs_le.mpr; constructor <;> linarith
  · right; left; apply abs_le.mpr; constructor <;> linarith

end Engel.Stage
