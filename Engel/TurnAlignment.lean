module

public import Engel.FineGrid

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

def MarkedWindow (Y : Stage) (γ : ℝ → Y.X) (A R o h : ℝ) :=
  ∀ w, 0 ≤ w → w ≤ 10^18*R → Y.Triptych γ A R o h w

theorem Mirror.align {B : ℝ} (M : Y.Mirror γ R u d) (S : Y.Scan γ A D R ρ)
    (inside : On A u ∧ On A (u+d))
    (small : Y.MarkedWindow γ A R o h)
    (big : Y.MarkedWindow γ A R B (d/4)) (side : u = B ∨ u = B+d)
    (size : 10^22*R ≤ h) (long : 4*h ≤ d) (l : o ≤ u) (r : u ≤ o+4*h+2*R) :
    |u-o| ≤ 10^10*R ∨ |u-(o+4*h)| ≤ 10^10*R := by
  have pos := S.pos
  have g := M.coarse S (small _ (by linarith) (by linarith)) size long l r
  rcases M.refine_grid S inside (small _ (by linarith) (by linarith)) size long g
    with e|e|⟨e,close⟩
  · exact Or.inl e
  · exact Or.inr e
  obtain ⟨x,y⟩ := abs_le.mp e
  have w : 0 ≤ 10^18*R := by linarith
  obtain ⟨_,_,_,_,_,a,_⟩ := small _ w le_rfl
  obtain ⟨_,_,_,_,_,b,_⟩ := big _ w le_rfl
  exfalso
  rcases side with f|f
  · refine S.incompatible a.m5 a.m6 b.m1 b.m2 (abs_of_nonneg w)
      (abs_of_nonneg w) (e := 10^16*R) ?_ ?_ (by linarith) <;>
      apply abs_le.mpr <;> constructor <;> linarith
  refine S.incompatible a.m2 a.m3 b.m6 b.m7 (abs_of_nonneg w)
    (by rw [abs_neg,abs_of_nonneg w]) (e := 10^16*R) ?_ ?_ (by linarith) <;>
    apply abs_le.mpr <;> constructor <;> linarith

end Engel.Stage
