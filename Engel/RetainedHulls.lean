module

public import Engel.AxialDomain
public import Engel.MaximalSelection

@[expose] public section

namespace Engel.Stage
open Cone Metric
variable {Y : Stage} {D L M T q : ℝ} {P : Set (Subgroup Y.G)} {E F : Subgroup Y.G}

/-- The directed edge test still needs the phase identification
for a normalizing translate. The edge comparison uses elements of
the given subgroup and both endpoints in their original order. -/
def DirectedTest (Y : Stage) (E : Subgroup Y.G) : Prop :=
  ∃ x y : Y.X, ∃ B : ℝ, (∀ g, Y.Moves x y B g → g ∈ E) ∧
    ∀ g : Y.G, E.map (MulAut.conj g).toMonoidHom = E →
      ∃ a ∈ E, ∃ b ∈ E, dist (a • x) (g • b • x) ≤ B ∧ dist (a • y) (g • b • y) ≤ B

theorem DirectedTest.mem (test : Y.DirectedTest E) (g : Y.G)
    (eq : E.map (MulAut.conj g).toMonoidHom = E) : g ∈ E := by
  obtain ⟨x,y,B,small,cmp⟩ := test
  obtain ⟨a,ha,b,hb,u,v⟩ := cmp g eq
  have mem : a⁻¹*(g*b) ∈ E := by
    apply small
    unfold Moves disp
    rw [← Y.iso a x,← Y.iso a y,mul_smul,smul_inv_smul,mul_smul,mul_smul,smul_inv_smul,mul_smul]
    exact ⟨u,v⟩
  simpa using E.mul_mem (E.mul_mem ha mem) (E.inv_mem hb)

variable [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
include cover seg hyp hd

theorem hull_candidates (pos : 0 < L)
    (inv : ∀ E ∈ P, ∀ g : Y.G, E.map (MulAut.conj g).toMonoidHom ∈ P)
    (ne : ∀ E ∈ P, (Y.spectrum E).Nonempty) (lower : ∀ E ∈ P, L < Y.systole E)
    (compare : ∀ E ∈ P, ∀ B ∈ P, Y.LargeOverlap D L (Y.orbitHull D E) (Y.orbitHull D B) →
      (E ≤ B ∨ B ≤ E) ∧ (E < B → 3/2*Y.systole B < Y.systole E)) :
    Y.Candidates D L P (Y.orbitHull D) := by
  refine ⟨pos,hd.le,inv,ne,lower,?_,compare⟩
  intro g t ht st
  obtain ⟨γ,axis⟩ := axis_exists cover seg hyp hd (stable_infinite st ht)
  exact ⟨γ,axis,fun _ _ mem => axis.in_hull mem hd.le⟩

theorem spectrum_line (ne : (Y.spectrum E).Nonempty) :
    ∃ γ : ℝ → Y.X, Line γ ∧ ∀ s, γ s ∈ Y.orbitHull D E := by
  obtain ⟨t,pos,g,hg,st⟩ := ne
  obtain ⟨γ,ax⟩ := axis_exists cover seg hyp hd (stable_infinite st pos)
  exact ⟨γ,ax.1,ax.in_hull hg hd.le⟩

variable (c : Y.Candidates D L P (Y.orbitHull D))
include c

theorem maximal_stabilizer (he : E ∈ MaxPairs P) (test : Y.DirectedTest E) (g : Y.G) :
    (g • ·) '' Y.orbitHull D E = Y.orbitHull D E ↔ g ∈ E := by
  refine ⟨fun fix => test.mem g ?_,hull_fixed D⟩
  by_contra neq
  apply c.maximal_separated _ (c.maximal_invariant _ he g) _ he neq
  rw [orbit_hull_image,fix]
  obtain ⟨γ,l,inside⟩ := spectrum_line cover seg hyp hd (c.translation E he.1)
  have near (s) : infDist (γ s) (Y.orbitHull D E) ≤ 5*D := by
    rw [infDist_zero_of_mem (inside s)]; positivity
  refine ⟨γ (2001*L),γ 0,?_,near _,near _,near _,near _⟩
  rw [l,sub_zero]
  exact lt_of_lt_of_le (by linarith [c.positive]) (le_abs_self _)

theorem retained_strong (he : E ∈ MaxPairs P ∪ Y.Axials T) : Strong D (Y.orbitHull D E) := by
  have ne : (Y.spectrum E).Nonempty := by
    rcases he with a|⟨g,t,pos,st,_,rfl⟩
    · exact c.translation E a.1
    exact ⟨t,pos,g,powerGroup_self _,st⟩
  obtain ⟨_,pos,g,hg,st⟩ := ne
  exact orbit_strong cover seg hyp hd hg (stable_infinite st pos)

theorem retained_separated (he : E ∈ MaxPairs P ∪ Y.Axials T) (hf : F ∈ MaxPairs P ∪ Y.Axials T)
    (ne : E ≠ F) (bound : Y.DisplacementBound (2*T+10^6*D) (2000*L))
    (rows : ∀ E ∈ MaxPairs P, ∃ V, Y.EdgeRows (Y.orbitHull D E) V D L q M)
    (room : T+2*q+21000*D ≤ M) :
    ¬ Y.LargeOverlap D L (Y.orbitHull D E) (Y.orbitHull D F) := by
  have mixed {A B} (a : A ∈ MaxPairs P) (b : B ∈ Y.Axials T) :
      ¬ Y.LargeOverlap D L (Y.orbitHull D A) (Y.orbitHull D B) := by
    rintro ⟨x,y,far,hx,ix,hy,iy⟩
    obtain ⟨V,r⟩ := rows A a
    obtain ⟨γ,_,inside⟩ := spectrum_line cover seg hyp hd (c.translation A a.1)
    exact far.not_ge (r.mixed_hulls cover seg hyp hd ⟨γ 0,inside 0⟩ b room hx hy ix iy)
  rcases he with a|a <;> rcases hf with b|b
  · exact c.maximal_separated _ a _ b ne
  · exact mixed a b
  · rintro ⟨x,y,far,hx,ix,hy,iy⟩
    exact mixed b a ⟨x,y,far,ix,hx,iy,hy⟩
  rintro ⟨x,y,far,hx,ix,hy,iy⟩
  exact far.not_ge (axial_overlap cover seg hyp hd bound a b ne hx hy ix iy)

end Engel.Stage
