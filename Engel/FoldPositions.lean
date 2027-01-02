module

public import Engel.ChordSites

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R e o h : ℝ}

structure FoldChart (Y : Stage) (γ : ℝ → Y.X) (A D R : ℝ) where
  a : Y.G
  b : Y.G
  x : Y.X
  unit : ℝ
  depth : ℕ
  ruler : Y.Ruler γ A
  hyp : Hyperbolic Y.X D
  delta : 0 < D
  room : 2*D ≤ R
  segment : Y.Segments
  fix : Y.disp a x ≤ R
  tolerance : ∀ i ≤ depth, |dist x (W a b i • x) - 2^(i+1)*unit| ≤ R

namespace FoldChart
variable (F : Y.FoldChart γ A D R)

def Placed (n : ℕ) (g : Y.G) (o h e : ℝ) : Prop :=
  n ≤ F.depth ∧ |h| = 2^(n+1)*F.unit ∧ Located γ A e (g • F.x) o ∧
    Located γ A e ((g*W F.a F.b n) • F.x) (o+h)

variable {F} {n : ℕ} {g : Y.G}

theorem Placed.move (t : F.Placed n g o h e) {o' h' : ℝ} (a : o = o') (b : h = h') :
    F.Placed n g o' h' e := a ▸ b ▸ t

theorem Placed.split (t : F.Placed (n+1) g o h e) :
    F.Placed n g o (h/2) (e+4*R) ∧
    F.Placed n (g*W F.a F.b (n+1)) (o+h) (-(h/2)) (e+4*R) := by
  obtain ⟨le,sz,l,r⟩ := t
  have nn : 0 < R := by linarith [F.room,F.delta]
  have half : |h/2| = 2^(n+1)*F.unit := by
    rw [abs_div,sz,pow_succ _ (n+1),abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring
  have k := (abs_le.mp (F.tolerance n (by omega))).2
  have hm : On A (o+h/2) := by
    obtain ⟨a,b⟩ := l.1
    obtain ⟨c,d⟩ := r.1
    exact ⟨by linarith,by linarith⟩
  let z := (g*W F.a F.b n) • F.x
  let z' := (g*W F.a F.b (n+1)*W F.a F.b n) • F.x
  have d : dist z z' ≤ R := by
    have eq : g*W F.a F.b (n+1)*W F.a F.b n = (g*W F.a F.b n)*F.a := by
      rw [W]; group
    unfold z z'; rw [eq,mul_smul (g*W F.a F.b n),Y.iso]; exact F.fix
  have q : Located γ A (e+2*R+2*D) z (o+h/2) := by
    apply F.ruler.interpolate F.hyp l r hm
    · rw [show o-(o+h/2) = -(h/2) by ring,show o+h-(o+h/2) = h/2 by ring,
        show o-(o+h) = -h by ring,abs_neg,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith
    · unfold z; rw [mul_smul,Y.iso,show o-(o+h/2) = -(h/2) by ring,abs_neg,half]; linarith
    rw [show o+h-(o+h/2) = h/2 by ring,half]
    have aux := dist_triangle_right ((g*W F.a F.b (n+1)) • F.x) z z'
    have eq : dist ((g*W F.a F.b (n+1)) • F.x) z' = dist F.x (W F.a F.b n • F.x) := by
      unfold z'; rw [mul_smul (g*W F.a F.b (n+1)),Y.iso]
    linarith
  have h' : Located γ A (e+4*R) z' (o+h/2) :=
    q.transfer (by linarith [dist_comm z z',F.room])
  refine ⟨⟨by omega,half,l.relax (by linarith),q.relax (by linarith [F.room])⟩,
    by omega,by rw [abs_neg,half],r.relax (by linarith),?_⟩
  rw [show o+h+-(h/2) = o+h/2 by ring]
  exact h'

theorem Placed.hinge (t : F.Placed (n+2) g o h e) :
    ∃ k : Y.G, F.Placed n k (o+h/2) (-(h/4)) (e+4*R+4*R) ∧
      F.Placed n (k*F.a) (o+h/2) (h/4) (e+4*R+4*R) := by
  refine ⟨g*W F.a F.b (n+1),t.split.1.split.2.move rfl (by ring),?_⟩
  have p := t.split.2.split.2
  rw [show g*W F.a F.b (n+2)*W F.a F.b (n+1) = g*W F.a F.b (n+1)*F.a by
    rw [W]; group] at p
  exact p.move (by ring) (by ring)

end FoldChart
end Engel.Stage
