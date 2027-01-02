module

public import Engel.Retention

@[expose] public section

namespace Engel
open Subgroup Bounds NC

/-- The initial displacement bound and local cone data suffice for all
projection and exit estimates. Choosing the fillings and producing the
geometric actions remain separate existence questions. -/
theorem geometric_assembly (d : Scales) (u b : ℕ) (r : Size)
    (sc : d.s = 10^27) (cap : d.U = (Bounds.U u:ℝ)) (cls : d.c = r.c)
    (lo : 2^(10^35 : ℕ) < u) (hi : u < 2^(3*(5*10^34) : ℕ))
    (classEq : r.c = c u) (countEq : d.R = R u)
    (Y : ℕ → Stage) [∀ i, ProperSpace (Y i).X] [∀ i, ProperlyDiscontinuousSMul (Y i).G (Y i).X]
    (cover : ∀ i, (Y i).CompactCover) (seg : ∀ i, (Y i).Segments)
    (hyp : ∀ i, Hyperbolic (Y i).X (10^8))
    (f : ∀ i, (Y i).G →* (Y (i+1)).G)
    (A : ∀ i, ConeAction (Y i) (Y (i+1)) (f i) (invEps u) (10^35))
    (base : ∀ i, (A i).project ((A i).base (Y i).base) = (Y (i+1)).base)
    (q : Words →* (Y 0).G) (gen : Function.Surjective q)
    (seed : ∃ w, q w ≠ 1 ∧ (Y 0).disp (q w) (Y 0).base ≤ 2*10^31)
    (start : ∀ a : (Y 0).G, IsOfFinOrder a → a = 1)
    (tree : ∀ a t, (Y 0).Stable a t → 0 < t → d.s/100 ≤ t)
    (first : ∀ j, f 0 (q (initial j b)) = 1)
    (tips : ∀ v : (A 0).nodes, ∀ g : (Y 1).G, g • v.val = v.val → g = 1)
    (initialBound : (Y 0).DisplacementBound (10^15) (Bounds.A u))
    (ch : ∀ i, (A i).Chords)
    (radii : ∀ i, 0 < i → (A i).Radii)
    (axes : ∀ i, 0 < i → (A i).ConeAxes)
    (up : ∀ i, 0 < i → ∀ v, (A i).StabilizerInput v r)
    (lengths : ∀ i, 0 < i → (A i).LengthFloor)
    (empty : ∀ i, 0 < i → IsEmpty (A i).nodes → Function.Injective (f i))
    (kill : ∀ i a, ¬ IsOfFinOrder a → ∀ t, (Y i).Stable a t → t ≤ 10^31 →
      IsOfFinOrder (f i a))
    (selects : ∀ i, 0 < i → ∀ a h, IsOfFinOrder a → IsOfFinOrder h →
      d.ell ≤ (Y i).energy a h → (Y i).energy a h ≤ 3*d.ell →
      ∃ v : (A i).nodes, f i a • v.val = v.val ∧ f i (W a h d.m) • v.val = v.val) :
    (∃ s : MarkedSequence d r.p b, s.Later ∧ s.Y = Y) ∧
    (∀ i a h t l, (Y i).Stable a t → IsConj a h →
      (∀ j < l, ¬ (Y i).elementary a (W a h j) ∧ (Y i).energy a (W a h j) ≤ d.U) →
      (d.s/100 ≤ t → l < d.R) ∧ (0 < t → t < d.s/100 → l < 3*d.R)) ∧
    (∀ i a h, IsOfFinOrder a → IsConj a h → (Y i).energy a h ≤ d.s →
      f i (W a h (d.index-1)) = f i a) ∧
    ∀ k ≥ d.index, Infinite (B k r.p) ∧ Monoid.exponent (B k r.p) = r.p ∧
      (OrderClasses (B k r.p) r.p).Infinite ∧
      ∃ (S : Type) (_ : Group S) (j : B k r.p →* S), Function.Surjective j ∧
        closure (Set.range (j ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = r.p := by
  have onto (i : ℕ) : Function.Surjective (iterateMarks f q i) := by
    induction i with
    | zero => exact gen
    | succ i ih => exact (A i).epi.comp ih
  have retained (i : ℕ) : Retained (Y i) u r := by
    induction i with
    | zero =>
      exact Retained.start (cover 0) (seg 0) (hyp 0) q gen (by rw [sc] at tree; exact tree)
        start initialBound
    | succ i ih =>
      apply ih.advance classEq (A i) (cover i) (seg i) (hyp i) (cover _) (seg _) (hyp _) (ch i)
        _ (iterateMarks f q _) (onto _)
      cases i with
      | zero =>
        exact Or.inl ((A 0).initial_torsion start tips (seg 1) (hyp 1) (b := 10^15)
          (by norm_num) (by norm_num) (by norm_num))
      | succ i => exact Or.inr ⟨radii _ (Nat.succ_pos i),axes _ (Nat.succ_pos i),up _ (Nat.succ_pos i),
          lengths _ (Nat.succ_pos i)⟩
  apply assemble d u b r sc cap cls Y cover seg hyp f A base q gen seed start tree first tips
    (fun i ip v => (A i).from_stabilizer (up i ip v)) lengths empty kill selects
  intro i
  rw [sc,countEq,cap]
  exact (retained i).projections classEq lo hi (cover i) (seg i) (hyp i)

end Engel
