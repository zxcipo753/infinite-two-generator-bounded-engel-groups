module

public import Engel.HingeMarks

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R o h w s c : ℝ} {T U : Bool → Y.X}

def Cell (Y : Stage) (γ : ℝ → Y.X) (A R : ℝ) (U : Bool → Y.X) (u v : ℝ) : Prop :=
  On A u ∧ On A v ∧ Y.Fits U (tips (γ u) (γ v)) (100*R)

theorem Cell.at_eq {a b u v : ℝ} (p : Y.Cell γ A R U a b) (l : a = u) (r : b = v) :
    Y.Cell γ A R U u v := l ▸ r ▸ p

/-- Seven marked turns and four cells of a long edge. Only the
central turn changes sign on reversing the edge. -/
structure Profile (Y : Stage) (γ : ℝ → Y.X) (A R : ℝ) (T U : Bool → Y.X)
    (o h w c : ℝ) : Prop where
  m1 : Y.Mark γ A R T (o+h/2) w
  m2 : Y.Mark γ A R T (o+h) w
  m3 : Y.Mark γ A R T (o+3*h/2) (-w)
  m4 : Y.Mark γ A R T (o+2*h) c
  m5 : Y.Mark γ A R T (o+5*h/2) w
  m6 : Y.Mark γ A R T (o+3*h) (-w)
  m7 : Y.Mark γ A R T (o+7*h/2) (-w)
  c1 : Y.Cell γ A R U o (o+h)
  c2 : Y.Cell γ A R U (o+2*h) (o+h)
  c3 : Y.Cell γ A R U (o+2*h) (o+3*h)
  c4 : Y.Cell γ A R U (o+4*h) (o+3*h)

theorem Profile.reverse (t : Y.Profile γ A R T U (o+4*h) (-h) (-w) c) :
    Y.Profile γ A R T U o h w c := by
  exact ⟨t.m7.at_eq (by ring) (by ring),
    t.m6.at_eq (by ring) (by ring),
    t.m5.at_eq (by ring) (by ring),
    t.m4.at_eq (by ring) (by ring),
    t.m3.at_eq (by ring) (by ring),
    t.m2.at_eq (by ring) (by ring),
    t.m1.at_eq (by ring) (by ring),
    t.c4.at_eq (by ring) (by ring),
    t.c3.at_eq (by ring) (by ring),
    t.c2.at_eq (by ring) (by ring),
    t.c1.at_eq (by ring) (by ring)⟩

namespace FoldChart
variable {F : Y.FoldChart γ A D R} {n : ℕ} {g : Y.G} {z : Y.X} {e : ℝ}

def cellModel (F : Y.FoldChart γ A D R) (n : ℕ) :=
  tips F.x (W F.a F.b (n+2) • F.x)

theorem Placed.cell (p : F.Placed (n+2) g o h e) (he : e ≤ 100*R) :
    Y.Cell γ A R (F.cellModel n) o (o+h) := by
  obtain ⟨_,_,l,r⟩ := p
  exact ⟨l.1,r.1,Fits.both (g := g) (l.2.trans he)
    (by rw [← mul_smul]; exact r.2.trans he)⟩

theorem Placed.profile (p : F.Placed (n+4) g o (4*h) (10*R))
    (sz : F.Sample n z w) (a : |s| = w)
    (sign : 0 ≤ h ∧ 0 ≤ s ∨ h ≤ 0 ∧ s ≤ 0) :
    Y.Profile γ A R (F.stamp z) (F.cellModel n) o h s s := by
  have pos : 0 < R := by linarith [F.room,F.delta]
  obtain ⟨l,r⟩ := p.split
  obtain ⟨a₁,a₂⟩ := l.split
  obtain ⟨a₄,a₃⟩ := r.split
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨b,u,v⟩ := a₁.hinge
    refine sample_mark u v sz a ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · left; constructor <;> linarith
    right; constructor <;> linarith
  · obtain ⟨b,u,v⟩ := l.hinge
    refine sample_mark (by simpa only [neg_div] using u.split.1) v.split.1 sz a ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · left; constructor <;> linarith
    right; constructor <;> linarith
  · obtain ⟨b,u,v⟩ := a₂.hinge
    refine sample_mark u v sz (by rwa [abs_neg]) ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · right; constructor <;> linarith
    left; constructor <;> linarith
  · obtain ⟨b,u,v⟩ := p.hinge
    refine sample_mark (by simpa only [neg_div] using u.split.1.split.1) v.split.1.split.1 sz a ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · left; constructor <;> linarith
    right; constructor <;> linarith
  · obtain ⟨b,u,v⟩ := a₃.hinge
    refine sample_mark u v sz a ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · left; constructor <;> linarith
    right; constructor <;> linarith
  · obtain ⟨b,u,v⟩ := r.hinge
    refine sample_mark (by simpa only [neg_div] using u.split.1) v.split.1 sz (by rwa [abs_neg]) ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · right; constructor <;> linarith
    left; constructor <;> linarith
  · obtain ⟨b,u,v⟩ := a₄.hinge
    refine sample_mark u v sz (by rwa [abs_neg]) ?_ (by linarith) (by ring)
    rcases sign with ⟨_,_⟩|⟨_,_⟩
    · right; constructor <;> linarith
    left; constructor <;> linarith
  · exact (a₁.cell (by linarith)).at_eq (by ring) (by ring)
  · exact (a₂.cell (by linarith)).at_eq (by ring) (by ring)
  · exact (a₃.cell (by linarith)).at_eq (by ring) (by ring)
  · exact (a₄.cell (by linarith)).at_eq (by ring) (by ring)

end FoldChart
end Engel.Stage
