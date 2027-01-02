module

public import Engel.ArmTest

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

variable {E B : Subgroup Y.G}

def Quiet (Y : Stage) (γ : ℝ → Y.X) (A R : ℝ) (g : Y.G) :=
  ∀ t, On A t → Y.disp g (γ t) ≤ 10^13*R

structure View (Y : Stage) (γ : ℝ → Y.X) (A R o d : ℝ) (E : Subgroup Y.G) : Prop where
  marks : Y.MarkedWindow γ A R o (d/4)
  left : Y.Detects γ R o d E
  right : Y.Detects γ R (o+d) d E
  turns : ∃ a ∈ E, ∃ b ∈ E, Y.Arm γ A R o d a ∧ Y.Arm γ A R (o+d) d b ∧
    ∀ N : Subgroup Y.G, (∀ g, Y.Quiet γ A R g → g ∈ N) → a ∈ N → b ∈ N → E ≤ N

structure Survey (Y : Stage) (γ : ℝ → Y.X) (A R L d : ℝ) (E : Subgroup Y.G) : Prop where
  large : 10^22*R ≤ d/4
  cap : d+R ≤ 4*L
  find : ∀ u, 800*L ≤ u → u ≤ 1200*L →
    ∃ o, o ≤ u ∧ u ≤ o+d+2*R ∧ Y.View γ A R o d E

theorem View.quiet {g : Y.G} (a : Y.View γ A R o d E)
    (q : Y.Quiet γ A R g) : g ∈ E := by
  obtain ⟨_,_,_,_,b,_,_⟩ := a.turns
  obtain ⟨_,lo,hi,_⟩ := b
  apply a.left
  exact ⟨q _ ⟨lo,by linarith⟩,q _ ⟨by linarith,by linarith⟩⟩

theorem Survey.include_turn {g : Y.G} (small : Y.Survey γ A R L d E)
    (S : Y.Scan γ A D R ρ) (long : d ≤ h) (l : 800*L ≤ u) (r : u ≤ 1200*L)
    (big : Y.MarkedWindow γ A R v (h/4)) (side : u=v ∨ u=v+h)
    (arm : Y.Arm γ A R u h g) : g ∈ E := by
  obtain ⟨o,lo,hi,p⟩ := small.find u l r
  obtain ⟨a,ha,b,hb,i,j,_⟩ := p.turns
  rcases arm.mirror.align S arm.inside p.marks big side small.large
      (by linarith) lo (by linarith) with e|e
  · exact p.left.capture i ha arm S long e
  rw [show o+4*(d/4) = o+d by ring] at e
  exact p.right.capture j hb arm S long e

theorem Survey.containment (small : Y.Survey γ A R L d E) (big : Y.Survey γ A R L h B)
    (S : Y.Scan γ A D R ρ) (long : d ≤ h) : B ≤ E := by
  have pos := S.pos
  have size := big.large
  have cap := big.cap
  obtain ⟨o,l,r,p⟩ := big.find (1000*L) (by linarith) (by linarith)
  obtain ⟨_,_,_,v⟩ := small.find o (by linarith) (by linarith)
  obtain ⟨_,_,_,_,a,b,c⟩ := p.turns
  exact c E (fun _ q => v.quiet q)
    (small.include_turn S long (by linarith) (by linarith) p.marks (Or.inl rfl) a)
    (small.include_turn S long (by linarith) (by linarith) p.marks (Or.inr rfl) b)

end Engel.Stage
