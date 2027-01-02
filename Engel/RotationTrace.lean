module

public import Engel.RotationWords

@[expose] public section

namespace Engel.Stage.Rotors.Wind
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ} (W : R.Wind)

/-- An edge contained in a translate of the enlarged generating set. -/
def Link (x y : Y.X) : Prop :=
  ∃ g ∈ W.larger, ∃ u, W.Seed u ∧ ∃ v, W.Seed v ∧ g • u = x ∧ g • v = y

variable {W} {n : ℕ} {a b x y : Y.X} {g : Y.G}

theorem link_seed (hx : W.Seed x) (hy : W.Seed y) : W.Link x y :=
  ⟨1,one_mem _,_,hx,_,hy,one_smul _ _,one_smul _ _⟩

theorem Link.shift (l : W.Link x y) (m : g ∈ W.larger) : W.Link (g • x) (g • y) := by
  obtain ⟨t,ht,u,hu,v,hv,rfl,rfl⟩ := l
  exact ⟨g*t,W.larger.mul_mem m ht,u,hu,v,hv,mul_smul _ _ _,mul_smul _ _ _⟩

/-- A word of n+1 rotations gives n+2 edges. The first and last
edges can be short, even of length zero. -/
theorem String.trace (s : W.String n a b g) (hx : W.Seed x) (hy : W.Seed y) :
    ∃ z : ℕ → Y.X, z 0 = x ∧ z 1 = a ∧ z (n+1) = g • b ∧ z (n+2) = g • y ∧
      Broken z (n+2) (3*D) D ∧ ∀ i < n+2, W.Link (z i) (z (i+1)) := by
  induction s generalizing x with
  | @last a r h ha hr ne old =>
    let z := fun i : ℕ => if i = 0 then x else if i = 1 then a else (r*h) • y
    have fix := R.fix a ha.1 r hr
    have hb := hy.shift old
    have u : W.Seed a := Or.inl ha
    refine ⟨z,rfl,rfl,by rw [mul_smul,smul_inv_smul,fix]; rfl,rfl,
      ⟨R.delta.le,by linarith [R.delta],R.hyp,?_,?_⟩,?_⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      change gp x ((r*h) • y) a ≤ _
      rw [mul_smul]
      exact bend ha hr ne hx hb
    · intros; omega
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact link_seed hx u
    have e := (link_seed u hb).shift (ha.sub hr)
    rw [fix,← mul_smul] at e
    exact e
  | @more n a b c r g ha hr ne diff tail ih =>
    have u : W.Seed a := Or.inl ha
    have v : W.Seed c := Or.inl tail.ends.1
    obtain ⟨w,start,first,last,stop,broken,link⟩ := ih u
    let z : ℕ → Y.X := fun i => Nat.casesOn i x (fun j => r • w j)
    have step (i : ℕ) : z (i+1) = r • w i := rfl
    have init : z 1 = a := by change r • w 0 = a; rw [start,R.fix _ ha.1 r hr]
    refine ⟨z,rfl,init,by rw [step,last,mul_smul],by rw [step,stop,mul_smul],
      ⟨R.delta.le,by linarith [R.delta],R.hyp,?_,?_⟩,?_⟩
    · rintro (_|i) hi
      · change gp x (r • w 1) (z 1) ≤ _
        rw [init,first]
        exact bend ha hr ne hx v
      rw [step i,step (i+2),step (i+1),gp_iso]
      exact broken.turn i (by omega)
    · rintro (_|i) hi hi'
      · omega
      rw [step i,step (i+1),Y.iso]
      by_cases eq : i = 0
      · rw [eq,start,first]
        linarith [R.sep _ ha.1 _ tail.ends.1.1 diff,R.scale,R.delta]
      exact broken.long i (by omega) (by omega)
    rintro (_|i) hi
    · change W.Link x (z 1); rw [init]; exact link_seed hx u
    rw [step i,step (i+1)]
    exact (link i (by omega)).shift (ha.sub hr)

theorem String.progress (s : W.String n a b g) (diff : a ≠ b) : R.Good g := by
  obtain ⟨z,start,first,last,stop,broken,_⟩ := s.trace (Or.inl s.ends.2) (Or.inl s.ends.1)
  have p := broken.backward (i := 0) (j := n+2) (by omega) le_rfl
  rw [start,stop,first] at p
  have f := broken.vertex (i := 1) (j := n+1) (l := n+2) (by omega) (by omega) le_rfl
  rw [first,stop,last] at f
  have length := R.sep _ s.ends.2.1 _ s.ends.1.1 (Ne.symm diff)
  have close : 11*D < gp b (g⁻¹ • a) a := by
    rw [← gp_iso g,smul_inv_smul]
    unfold gp at f ⊢
    linarith [R.delta,R.scale,Y.iso g b a,Y.iso g a b,dist_comm a b,dist_comm (g • b) a,
      dist_comm a (g • b),dist_nonneg (x := g • b) (y := a),dist_comm (g • a) a]
  refine Or.inr (Or.inr ⟨a,?_,?_⟩)
  · unfold disp
    unfold gp at f
    linarith [R.delta,R.scale,Y.iso g b a,dist_nonneg (x := g • b) (y := a)]
  rw [gp_comm]
  exact (gp_turn R.hyp p (by linarith [R.delta] : 3*D+D+D < gp b (g⁻¹ • a) a)).trans
    (by linarith [R.delta])

theorem String.good (s : W.String n a b g) : R.Good g := by
  induction n using Nat.strong_induction_on generalizing a b g with
  | h n ih =>
  by_cases diff : a = b
  case neg => exact s.progress diff
  cases s with
  | @last c r h hc hr _ old =>
      have fix : h • a = a := by
        have k : a = h⁻¹ • a := diff
        exact (congrArg (h • ·) k).trans (smul_inv_smul _ _)
      exact Or.inr (Or.inl ⟨_,hc.1,(R.N a).mul_mem hr ((W.good _ old).fixed hc.1 fix)⟩)
  | @more j c b d r v hc hr _ _ tail =>
      subst b
      have e : R.Good (v*r) := by
        rcases tail.merge hr with old|⟨k,lt,x,y,t⟩
        · exact W.good _ old
        exact ih k lt t
      simpa [mul_assoc] using e.transport r


theorem larger_good (m : g ∈ W.larger) : R.Good g := by
  obtain ⟨n,h⟩ := words m
  rcases h with h|⟨_,_,_,_,s⟩
  · exact W.good _ h
  exact s.good

end Engel.Stage.Rotors.Wind
