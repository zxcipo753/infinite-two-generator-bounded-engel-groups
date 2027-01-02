module

public import Engel.PairCandidates

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y : Stage} {D L : ℝ} {P : Set (Subgroup Y.G)} {hull : Subgroup Y.G → Set Y.X}

def MaxPairs (P : Set (Subgroup Y.G)) :=
  {E ∈ P | ∀ B ∈ P, E ≤ B → B ≤ E}

theorem undo_conjugate (E : Subgroup Y.G) (g : Y.G) :
    (E.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = E := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    change y ∈ E at hy
    simpa only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,← mul_assoc,
      inv_mul_cancel_left,inv_mul_cancel,one_mul,inv_mul_cancel_right] using hy
  intro hx
  refine ⟨_,⟨x,hx,rfl⟩,?_⟩
  simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  group

namespace Candidates
variable (c : Y.Candidates D L P hull)
include c

theorem maximal_invariant (E) (he : E ∈ MaxPairs P) (g : Y.G) :
    E.map (MulAut.conj g).toMonoidHom ∈ MaxPairs P := by
  refine ⟨c.invariant E he.1 g,?_⟩
  intro B hb le
  have a := map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) le
  rw [undo_conjugate] at a
  have b := map_mono (f := (MulAut.conj g).toMonoidHom)
    (he.2 _ (c.invariant _ hb g⁻¹) a)
  have t := undo_conjugate B g⁻¹
  rw [inv_inv] at t
  rwa [t] at b

theorem maximal_separated (E) (he : E ∈ MaxPairs P) (B) (hb : B ∈ MaxPairs P)
    (ne : E ≠ B) : ¬ Y.LargeOverlap D L (hull E) (hull B) := by
  intro h
  rcases (c.overlap E he.1 B hb.1 h).1 with a|a
  · exact ne (le_antisymm a (he.2 B hb.1 a))
  exact ne (le_antisymm (hb.2 E he.1 a) a)

/-- Each strict enlargement decreases the systole by more than L/2. -/
theorem maximal_above {E} (he : E ∈ P) : ∃ B ∈ MaxPairs P, E ≤ B := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Y.systole E / (L/2))
  have hp := c.positive
  have cap := (div_lt_iff₀ (by linarith : 0 < L/2)).mp hn
  clear hn
  induction n generalizing E with
  | zero => simp only [Nat.cast_zero,zero_mul] at cap; linarith [c.floor _ he]
  | succ n ih =>
    by_cases h : ∀ B ∈ P, E ≤ B → B ≤ E
    · exact ⟨E,⟨he,h⟩,le_rfl⟩
    push Not at h
    obtain ⟨B,hb,le,lt⟩ := h
    have r := (c.overlap E he B hb (c.shared he hb le_rfl le (c.translation E he))).2
      (lt_of_le_not_ge le lt)
    rw [Nat.cast_succ] at cap
    obtain ⟨U,hu,u⟩ := ih hb (by linarith [c.floor B hb])
    exact ⟨U,hu,le.trans u⟩

theorem finite_orbits [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (m : ℕ) (R : ℝ)
    (source : ∀ E ∈ P, ∃ a b, Y.energy a b ≤ R ∧ Y.finiteExtension (Y.pairSpan m a b) E) :
    ∃ S : Set (Subgroup Y.G), S.Finite ∧ S ⊆ MaxPairs P ∧
      ∀ E ∈ MaxPairs P, ∃ g : Y.G, E.map (MulAut.conj g).toMonoidHom ∈ S := by
  classical
  obtain ⟨T,fin,move⟩ := bounded_pairs cover R
  let good := fun (p : Y.G × Y.G) (E : Subgroup Y.G) =>
    E ∈ P ∧ Y.pairSpan m p.1 p.2 ≤ E ∧ Y.spectrum E = Y.spectrum (Y.pairSpan m p.1 p.2)
  have ch (p) : ∃ B, ∀ E, good p E → E = B := by
    by_cases h : ∃ B, good p B
    · obtain ⟨B,hb,a,t⟩ := h
      exact ⟨B,fun E he => c.unique he.1 hb he.2.1 a he.2.2 t⟩
    exact ⟨⊥,fun E he => (h ⟨E,he⟩).elim⟩
  choose b hb using ch
  refine ⟨b '' T ∩ MaxPairs P,(fin.image b).inter_of_left _,Set.inter_subset_right,?_⟩
  intro E he
  obtain ⟨x,y,bd,e⟩ := source E he.1
  obtain ⟨g,hg⟩ := move x y bd
  refine ⟨g,⟨_,hg,(hb _ _ ?_).symm⟩,c.maximal_invariant E he g⟩
  refine ⟨c.invariant E he.1 g,?_,?_⟩ <;> dsimp only
  · rw [← pairSpan_map]
    exact map_mono e.1
  rw [← pairSpan_map,spectrum_conjugate,spectrum_conjugate,e.spectrum]

end Candidates
end Engel.Stage
