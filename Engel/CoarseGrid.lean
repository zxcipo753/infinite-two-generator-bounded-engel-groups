module

public import Engel.ScanConflicts

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

/-- A centre has a left and a right neighbour with the opposite central sign. -/
def Triptych (Y : Stage) (γ : ℝ → Y.X) (A R o h w : ℝ) :=
  ∃ T U c, (c=w ∨ c= -w) ∧ Y.Profile γ A R T U (o-4*h) h w (-c) ∧
    Y.Profile γ A R T U o h w c ∧ Y.Profile γ A R T U (o+4*h) h w (-c)

def NearGrid (o h u R : ℝ) :=
  |2*(u-o)-0*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-1*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-2*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-3*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-4*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-5*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-6*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-7*h| ≤ 4*(10^9*R) ∨
  |2*(u-o)-8*h| ≤ 4*(10^9*R)

set_option maxHeartbeats 1800000 in
theorem Mirror.coarse (M : Y.Mirror γ R u d) (S : Y.Scan γ A D R ρ)
    (p : Y.Triptych γ A R o h (10^9*R))
    (size : 10^22*R ≤ h) (long : 4*h ≤ d) (l : o ≤ u) (r : u ≤ o+4*h+2*R) :
    NearGrid o h u R := by
  obtain ⟨T,U,_,_,a,b,c⟩ := p
  have pos := S.pos
  have w : 0 ≤ 10^9*R := by linarith
  have g₀ : 0*h-4*(10^9*R) ≤ 2*(u-o) := by linarith
  by_cases e₀ : 2*(u-o) ≤ 0*h+4*(10^9*R)
  · left; exact abs_le.mpr ⟨by linarith only [g₀],by linarith only [e₀]⟩
  have f₀ := lt_of_not_ge e₀
  by_cases g₁ : 2*(u-o) < 1*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S a.m2 a.m6
      (abs_of_nonneg w) (by linarith only [pos]) (by linarith only [pos,size,long,f₀,g₁])
      (by linarith only [pos,size,long,f₀,g₁]) (by linarith only [pos,size,long,f₀,g₁]) b.c2 (b.c4.at_eq (by ring) (by ring)) ?_
    right; constructor <;> linarith only [pos,size,long,f₀,g₁]
  replace g₁ := le_of_not_gt g₁
  by_cases e₁ : 2*(u-o) ≤ 1*h+4*(10^9*R)
  · right; left; exact abs_le.mpr ⟨by linarith only [g₁],by linarith only [e₁]⟩
  have f₁ := lt_of_not_ge e₁
  by_cases g₂ : 2*(u-o) < 2*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S a.m2 a.m6
      (abs_of_nonneg w) (by linarith only [pos]) (by linarith only [pos,size,long,f₁,g₂])
      (by linarith only [pos,size,long,f₁,g₂]) (by linarith only [pos,size,long,f₁,g₂]) b.c3 (c.c1.at_eq (by ring) (by ring)) ?_
    left; constructor <;> linarith only [pos,size,long,f₁,g₂]
  replace g₂ := le_of_not_gt g₂
  by_cases e₂ : 2*(u-o) ≤ 2*h+4*(10^9*R)
  · right; right; left; exact abs_le.mpr ⟨by linarith only [g₂],by linarith only [e₂]⟩
  have f₂ := lt_of_not_ge e₂
  by_cases g₃ : 2*(u-o) < 3*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S a.m6 (b.m2.at_eq rfl (show 10^9*R = -(-(10^9*R)) by ring))
      (by rw [abs_neg,abs_of_nonneg w]) (by linarith only [pos]) (by linarith only [pos,size,long,f₂,g₃])
      (by linarith only [pos,size,long,f₂,g₃]) (by linarith only [pos,size,long,f₂,g₃]) b.c2 (b.c4.at_eq (by ring) (by ring)) ?_
    right; constructor <;> linarith only [pos,size,long,f₂,g₃]
  replace g₃ := le_of_not_gt g₃
  by_cases e₃ : 2*(u-o) ≤ 3*h+4*(10^9*R)
  · right; right; right; left; exact abs_le.mpr ⟨by linarith only [g₃],by linarith only [e₃]⟩
  have f₃ := lt_of_not_ge e₃
  by_cases g₄ : 2*(u-o) < 4*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S a.m6 (b.m2.at_eq rfl (show 10^9*R = -(-(10^9*R)) by ring))
      (by rw [abs_neg,abs_of_nonneg w]) (by linarith only [pos]) (by linarith only [pos,size,long,f₃,g₄])
      (by linarith only [pos,size,long,f₃,g₄]) (by linarith only [pos,size,long,f₃,g₄]) b.c3 (c.c1.at_eq (by ring) (by ring)) ?_
    left; constructor <;> linarith only [pos,size,long,f₃,g₄]
  replace g₄ := le_of_not_gt g₄
  by_cases e₄ : 2*(u-o) ≤ 4*h+4*(10^9*R)
  · right; right; right; right; left; exact abs_le.mpr ⟨by linarith only [g₄],by linarith only [e₄]⟩
  have f₄ := lt_of_not_ge e₄
  by_cases g₅ : 2*(u-o) < 5*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S a.m6 (b.m2.at_eq rfl (show 10^9*R = -(-(10^9*R)) by ring))
      (by rw [abs_neg,abs_of_nonneg w]) (by linarith only [pos]) (by linarith only [pos,size,long,f₄,g₅])
      (by linarith only [pos,size,long,f₄,g₅]) (by linarith only [pos,size,long,f₄,g₅]) b.c4 (c.c2.at_eq (by ring) (by ring)) ?_
    right; constructor <;> linarith only [pos,size,long,f₄,g₅]
  replace g₅ := le_of_not_gt g₅
  by_cases e₅ : 2*(u-o) ≤ 5*h+4*(10^9*R)
  · right; right; right; right; right; left; exact abs_le.mpr ⟨by linarith only [g₅],by linarith only [e₅]⟩
  have f₅ := lt_of_not_ge e₅
  by_cases g₆ : 2*(u-o) < 6*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S a.m6 (b.m2.at_eq rfl (show 10^9*R = -(-(10^9*R)) by ring))
      (by rw [abs_neg,abs_of_nonneg w]) (by linarith only [pos]) (by linarith only [pos,size,long,f₅,g₆])
      (by linarith only [pos,size,long,f₅,g₆]) (by linarith only [pos,size,long,f₅,g₆]) c.c1 (c.c3.at_eq (by ring) (by ring)) ?_
    left; constructor <;> linarith only [pos,size,long,f₅,g₆]
  replace g₆ := le_of_not_gt g₆
  by_cases e₆ : 2*(u-o) ≤ 6*h+4*(10^9*R)
  · right; right; right; right; right; right; left; exact abs_le.mpr ⟨by linarith only [g₆],by linarith only [e₆]⟩
  have f₆ := lt_of_not_ge e₆
  by_cases g₇ : 2*(u-o) < 7*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S b.m2 b.m6
      (abs_of_nonneg w) (by linarith only [pos]) (by linarith only [pos,size,long,f₆,g₇])
      (by linarith only [pos,size,long,f₆,g₇]) (by linarith only [pos,size,long,f₆,g₇]) b.c4 (c.c2.at_eq (by ring) (by ring)) ?_
    right; constructor <;> linarith only [pos,size,long,f₆,g₇]
  replace g₇ := le_of_not_gt g₇
  by_cases e₇ : 2*(u-o) ≤ 7*h+4*(10^9*R)
  · right; right; right; right; right; right; right; left; exact abs_le.mpr ⟨by linarith only [g₇],by linarith only [e₇]⟩
  have f₇ := lt_of_not_ge e₇
  by_cases g₈ : 2*(u-o) < 8*h-4*(10^9*R)
  · exfalso
    refine M.off_grid S b.m2 b.m6
      (abs_of_nonneg w) (by linarith only [pos]) (by linarith only [pos,size,long,f₇,g₈])
      (by linarith only [pos,size,long,f₇,g₈]) (by linarith only [pos,size,long,f₇,g₈]) c.c1 (c.c3.at_eq (by ring) (by ring)) ?_
    left; constructor <;> linarith only [pos,size,long,f₇,g₈]
  replace g₈ := le_of_not_gt g₈
  right; right; right; right; right; right; right; right; exact abs_le.mpr ⟨by linarith only [g₈],by linarith only [pos,r]⟩

end Engel.Stage
