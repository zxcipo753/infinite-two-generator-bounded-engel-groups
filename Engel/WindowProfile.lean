module

public import Engel.TurnAlignment

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

namespace FoldChart
open Factors
variable {C : Type} [Group C] {F : Y.FoldChart γ A D R} {n : ℕ} {z : Y.X}

theorem edge_profile (depth : n+4 ≤ F.depth) (len : d = 2^(n+4+1)*F.unit)
    (pos : 0 ≤ d) (sz : F.Sample n z w) (l : On A o) (r : On A (o+d))
    {g : Y.G} {j : Bool} (near : dist (g • (if j then W F.a F.b (n+4) else (1:Y.G)) • F.x)
        (γ o) ≤ 10*R)
    (far : dist (g • (if !j then W F.a F.b (n+4) else (1:Y.G)) • F.x)
        (γ (o+d)) ≤ 10*R) :
    Y.Profile γ A R (F.stamp z) (F.cellModel n) o (d/4) w (if j then -w else w) := by
  cases j <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,
    one_smul,← mul_smul] at near far ⊢
  · have p : F.Placed (n+4) g o d (10*R) :=
      ⟨depth,by rw [abs_of_nonneg pos,len],⟨l,near⟩,r,far⟩
    exact (p.move rfl (show d = 4*(d/4) by ring)).profile sz
      (abs_of_nonneg sz.1) (Or.inl ⟨by linarith,sz.1⟩)
  have p : F.Placed (n+4) g (o+d) (-d) (10*R) :=
    ⟨depth,by rw [abs_neg,abs_of_nonneg pos,len],⟨r,far⟩,by rw [add_neg_cancel_right]; exact ⟨l,near⟩⟩
  apply Profile.reverse
  exact (p.move (by ring) (by ring)).profile sz (by rw [abs_neg,abs_of_nonneg sz.1])
    (Or.inr ⟨by linarith,by linarith [sz.1]⟩)

theorem window_profile {P : Y.TwoPoles C D ρ d R}
    (depth : n+4 ≤ F.depth) (len : d = 2^(n+4+1)*F.unit)
    (pole : ∀ j : Bool, P.p j = (if j then W F.a F.b (n+4) else (1:Y.G)) • F.x)
    (big : 10^22*R ≤ d/4) (l : 0 ≤ o-d) (r : o+2*d ≤ A)
    (edge : P.Window γ o) : Y.MarkedWindow γ A R o (d/4) := by
  intro w pw cap
  have pos : 0 < R := by linarith [F.delta,F.room]
  have dn : 0 ≤ d := by linarith
  have h : d = 16*(2^(n+1)*F.unit) := by
    rw [len,show n+4+1 = n+1+4 by omega,pow_add]; ring
  obtain ⟨z,sz⟩ := F.sample_exists (by omega : n ≤ F.depth) pw (by linarith)
  obtain ⟨v,j,a,b,_,_,left,mid,right⟩ := edge
  have get {u : ℝ} {g : Factors.Star C} {i : Bool} (e : P.EdgeAt γ u g i)
      (lo : 0 ≤ u) (hi : u+d ≤ A) :
      Y.Profile γ A R (F.stamp z) (F.cellModel n) u (d/4) w (if i then -w else w) := by
    refine edge_profile depth len dn sz ⟨lo,by linarith⟩ ⟨by linarith,hi⟩ (g := P.f g)
      (by rw [← pole]; exact e.1) (by rw [← pole]; exact e.2)
  refine ⟨_,_,if j then -w else w,by cases j <;> simp,?_,get mid (by linarith) (by linarith),?_⟩
  · rw [show o-4*(d/4) = o-d by ring,show -(if j then -w else w) = (if !j then -w else w)
        by cases j <;> simp]
    exact get left l (by linarith)
  rw [show o+4*(d/4) = o+d by ring,show -(if j then -w else w) = (if !j then -w else w)
        by cases j <;> simp]
  exact get right (by linarith) (by linarith)

end FoldChart
end Engel.Stage
