module

public import Engel.ScanGeometry

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

theorem Scan.shift {s' e : ℝ} (S : Y.Scan γ A D R ρ)
    (a : Y.Mark γ A R T u s) (b : Y.Mark γ A R U v s')
    (ea : |s| = w) (eb : |s'| = w) (near : |u-v| ≤ e) :
    Y.Fits (Y.ends γ u w) (Y.ends γ v w) e := by
  obtain ⟨l,r⟩ := a.sites ea
  obtain ⟨p,q⟩ := b.sites eb
  rw [ends_eq,ends_eq]
  apply Fits.both (g := (1:Y.G))
  · rw [one_smul,S.ruler.spacing l p,sub_sub_sub_cancel_right]; exact near
  rw [one_smul,S.ruler.spacing r q,add_sub_add_right_eq_sub]; exact near

theorem Scan.incompatible {x y s' e : ℝ} (S : Y.Scan γ A D R ρ)
    (a : Y.Mark γ A R T u s) (b : Y.Mark γ A R T v (-s))
    (c : Y.Mark γ A R U x s') (f : Y.Mark γ A R U y s')
    (ea : |s| = w) (eb : |s'| = w) (l : |u-x| ≤ e) (r : |v-y| ≤ e)
    (wide : 1000*R+10*e < w) : False := by
  have z := ((S.shift a c ea eb l).trans (c.agree f eb (le_refl _))).trans
    (S.shift b f (by rwa [abs_neg]) eb r).symm
  have k := Fits.conflict S.square z (a.oppose b ea (le_refl _))
  rw [S.ruler.width a ea] at k
  linarith [S.bound,S.pos,(abs_nonneg _).trans l]

theorem Mirror.excludes {e : ℝ} (M : Y.Mirror γ R u d)
    (S : Y.Scan γ A D R ρ) (inside : On A u ∧ On A (u+d))
    (a : Y.Mark γ A R T t s) (b : Y.Mark γ A R T v s)
    (eq : |s| = w) (wide : 1000*R+10*e < w)
    (lo : u-d+w ≤ t) (hi : t ≤ u-w) (near : |2*u-t-v| ≤ e) : False := by
  have pw : 0 ≤ w := eq ▸ abs_nonneg s
  have z := grid_reflection pw lo hi M
  have aux : Y.Fits (Y.ends γ (2*u-t) w) (Y.ends γ v w) e := by
    obtain ⟨l,r⟩ := b.sites eq
    have i := inside.1.1
    have j := inside.2.2
    rw [ends_eq,ends_eq]
    apply Fits.both (g := (1:Y.G))
    · rw [one_smul,S.ruler.spacing ⟨by linarith,by linarith⟩ l,sub_sub_sub_cancel_right]
      exact near
    rw [one_smul,S.ruler.spacing ⟨by linarith,by linarith⟩ r,add_sub_add_right_eq_sub]
    exact near
  have h := Fits.conflict S.square (a.agree b eq (le_refl _)) (z.trans aux.flip)
  rw [S.ruler.width a eq] at h
  linarith [S.pos,S.bound,(abs_nonneg _).trans near]

theorem Mirror.off_grid {i j : ℝ} (M : Y.Mirror γ R u d)
    (S : Y.Scan γ A D R ρ)
    (a : Y.Mark γ A R T t s) (b : Y.Mark γ A R T v (-s))
    (eq : |s| = w) (wide : 10000*R < w)
    (lo : u-d+w ≤ t) (hi : v ≤ u-w) (lt : t ≤ v)
    (p : Y.Cell γ A R U i j) (q : Y.Cell γ A R U (i+(v-t)) (j+(v-t)))
    (inside : i ≤ 2*u-v-w ∧ 2*u-v+w ≤ j ∨ j ≤ 2*u-v-w ∧ 2*u-v+w ≤ i) : False := by
  have pw : 0 ≤ w := eq ▸ abs_nonneg s
  have r := Cell.repeat_at S p q inside pw
  rw [show 2*u-v+(v-t) = 2*u-t by ring] at r
  have z := reflected_conflict S.square
    ((grid_reflection pw lo (lt.trans hi) M).relax
      (show 30*R ≤ 300*R by linarith [S.pos]))
    ((grid_reflection pw (lo.trans lt) hi M).relax (by linarith [S.pos]))
    r.symm (a.oppose b eq (by linarith [S.pos]))
  rw [S.ruler.width a eq] at z
  linarith [S.bound,S.pos]

end Engel.Stage
