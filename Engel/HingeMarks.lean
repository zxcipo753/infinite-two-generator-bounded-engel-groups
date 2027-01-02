module

public import Engel.FoldPositions

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R e o h u w : ℝ}
    {T : Bool → Y.X}

/-- The order of the two marks is recorded by the sign of w. -/
def Mark (Y : Stage) (γ : ℝ → Y.X) (A R : ℝ) (T : Bool → Y.X) (u w : ℝ) : Prop :=
  On A (u-w) ∧ On A (u+w) ∧ Y.Fits T (Y.ends γ u w) (100*R)

theorem Mark.at_eq (a : Y.Mark γ A R T u w) {v r : ℝ} (e : u = v) (f : w = r) :
    Y.Mark γ A R T v r := e ▸ f ▸ a

namespace FoldChart
variable {F : Y.FoldChart γ A D R} {n : ℕ} {g : Y.G} {z : Y.X}

def Sample (F : Y.FoldChart γ A D R) (n : ℕ) (z : Y.X) (w : ℝ) :=
  0 ≤ w ∧ w ≤ 2^(n+1)*F.unit ∧ dist F.x z = w ∧
    dist z (W F.a F.b n • F.x) = dist F.x (W F.a F.b n • F.x) - w

theorem sample_exists (F : Y.FoldChart γ A D R) (hn : n ≤ F.depth)
    (hw : 0 ≤ w) (hi : w + R ≤ 2^(n+1)*F.unit) : ∃ z, F.Sample n z w := by
  obtain ⟨p,_,l,r⟩ := F.segment F.x (W F.a F.b n • F.x) w hw
    (by linarith [abs_le.mp (F.tolerance n hn)])
  exact ⟨p,hw,by linarith [F.room,F.delta],l,r⟩

theorem Placed.sample (p : F.Placed n g o h e) {s : ℝ}
    (sz : F.Sample n z w) (a : |s| = w) (sign : 0 ≤ h ∧ 0 ≤ s ∨ h ≤ 0 ∧ s ≤ 0)
    (err : e ≤ 90*R) : Located γ A (100*R) (g • z) (o+s) := by
  obtain ⟨le,len,l,r⟩ := p
  obtain ⟨_,hi,d₁,d₂⟩ := sz
  have tri : On A (o+s) ∧ |o-(o+s)| + |o+h-(o+s)| = |o-(o+h)| := by
    have t : |s| ≤ |h| := by rwa [a,len]
    obtain ⟨l₁,l₂⟩ := l.1
    obtain ⟨r₁,r₂⟩ := r.1
    rcases sign with ⟨ph,ps⟩|⟨ph,ps⟩
    · rw [abs_of_nonneg ps,abs_of_nonneg ph] at t
      rw [abs_of_nonpos (by linarith : o-(o+s) ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ o+h-(o+s)),abs_of_nonpos (by linarith : o-(o+h) ≤ 0)]
      exact ⟨⟨by linarith,by linarith⟩,by ring⟩
    rw [abs_of_nonpos ps,abs_of_nonpos ph] at t
    rw [abs_of_nonneg (by linarith : 0 ≤ o-(o+s)),
      abs_of_nonpos (by linarith : o+h-(o+s) ≤ 0),abs_of_nonneg (by linarith : 0 ≤ o-(o+h))]
    exact ⟨⟨by linarith,by linarith⟩,by ring⟩
  have k : |o-(o+s)| = w := by rw [show o-(o+s) = -s by ring,abs_neg,a]
  have j : |o-(o+h)| = 2^(n+1)*F.unit := by rw [show o-(o+h) = -h by ring,abs_neg,len]
  refine (F.ruler.interpolate F.hyp (f := R) l r tri.1 tri.2 ?_ ?_).relax
    (by linarith [F.room,F.delta])
  · rw [Y.iso,d₁,k]; linarith [F.room,F.delta]
  rw [mul_smul,Y.iso,dist_comm,d₂]
  linarith [tri.2,abs_le.mp (F.tolerance n le)]

def stamp (F : Y.FoldChart γ A D R) (z : Y.X) := tips z (F.a • z)

theorem sample_mark {s t : ℝ} (l : F.Placed n g u (-h) e)
    (r : F.Placed n (g*F.a) u h e) (sz : F.Sample n z w) (a : |s| = w)
    (sign : 0 ≤ h ∧ 0 ≤ s ∨ h ≤ 0 ∧ s ≤ 0) (err : e ≤ 90*R) (eq : u = t) :
    Y.Mark γ A R (F.stamp z) t s := by
  subst t
  have left := l.sample sz (s := -s) (by rwa [abs_neg])
    (by rcases sign with ⟨_,_⟩|⟨_,_⟩; right; constructor <;> linarith; left; constructor <;> linarith) err
  have right := r.sample sz a sign err
  refine ⟨left.1,right.1,?_⟩
  rw [ends_eq]
  exact Fits.both (g := g) left.2 (by rw [← mul_smul]; exact right.2)

end FoldChart
end Engel.Stage
