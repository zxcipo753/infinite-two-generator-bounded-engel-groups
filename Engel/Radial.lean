module

public import Engel.Comparison

@[expose] public section

namespace Engel.Cone
open Real
open scoped Classical

variable {X : Type} [MetricSpace X] {D ρ a b r t : ℝ} {S : Set (Piece X D)}
  {p q w : Point S ρ} {Y Z : S} {x y : X}

theorem radial_lower (hr : 0 ≤ r) (ht : 0 ≤ t) (θ : ℝ) : |r-t| ≤ polar r t θ := by
  have h : cosh (r-t) ≤ cosh (polar r t θ) := by
    rw [cosh_sub,polar_law hr ht]
    exact sub_le_sub_left (mul_le_of_le_one_right
      (mul_nonneg (sinh_nonneg_iff.mpr hr) (sinh_nonneg_iff.mpr ht)) (cos_le_one θ)) _
  simpa only [abs_of_nonneg (polar_pos hr ht θ)] using cosh_le_cosh.mp h

theorem Walk.concat (h : Walk p q a) (k : Walk q w b) : Walk p w (a+b) := by
  induction k with
  | start => rwa [add_zero]
  | flat _ _ ih => rw [← add_assoc]; exact ih.flat _
  | arc _ i j ih => rw [← add_assoc]; exact ih.arc i j

theorem Walk.rev (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (h : Walk p q a) : Walk q p a := by
  induction h with
  | start => exact .start
  | @flat x a _ y ih =>
    have e := (Walk.flat (S := S) (ρ := ρ) (x := y) .start x).concat ih
    rwa [zero_add,dist_comm,add_comm] at e
  | @arc q z a _ Y x y r t i j ih =>
    have e := (Walk.arc .start j i).concat ih
    rw [zero_add,add_comm,stepCost,(laws Y).symm _ (j.bounds hr).1 _ (i.bounds hr).1,
      polar_symm] at e
    exact e

theorem to_base (ne : ∀ Y : S, Y.val.carrier.Nonempty) (p : Point S ρ) :
    ∃ x a, Walk p (.base x) a := by
  cases p with
  | base x => exact ⟨_,_,.start⟩
  | apex Y =>
    obtain ⟨x,hx⟩ := ne Y
    exact ⟨_,_,.arc .start (.tip hx) (.rim hx)⟩
  | inner Y x hx r h₁ h₂ =>
    exact ⟨_,_,.arc .start (.inside hx r h₁ h₂) (.rim hx)⟩

theorem connected (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (p q : Point S ρ) :
    {a | Walk p q a}.Nonempty := by
  obtain ⟨x,a,h⟩ := to_base ne p
  obtain ⟨y,b,k⟩ := to_base ne q
  exact ⟨_,(h.flat y).concat (k.rev hr laws)⟩

theorem glued_symm (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (p q : Point S ρ) : glued p q = glued q p := by
  unfold glued
  congr 1
  ext a
  exact ⟨Walk.rev hr laws,Walk.rev hr laws⟩

theorem glued_triangle (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (p q w : Point S ρ) :
    glued p w ≤ glued p q + glued q w := by
  apply sub_le_iff_le_add.mp
  apply le_csInf (connected hr laws ne p q)
  intro a ha
  apply sub_le_iff_le_add.mpr
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  exact le_csInf (connected hr laws ne q w) fun b hb =>
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact (Walk.concat ha hb).upper hr)

/-- Distance from an apex to the rim, extended with opposite slope
over the other cones. This function varies by at most the step cost. -/
noncomputable def height (Y : S) : Point S ρ → ℝ
  | .base _ => ρ
  | .apex Z => if Z = Y then 0 else 2*ρ
  | .inner Z _ _ r _ _ => if Z = Y then r else 2*ρ-r

theorem Coord.height_eq (i : Coord Z x r p) (Y : S) :
    height Y p = if Z = Y then r else 2*ρ-r := by
  cases i <;> simp only [height,sub_zero]; split <;> ring

theorem Walk.height_bound (hr : 1 ≤ ρ) (h : Walk p q a) (Y : S) :
    height Y q ≤ height Y p + a := by
  induction h with
  | start => simp
  | flat _ _ ih =>
    simp only [height] at ih ⊢
    exact ih.trans (by gcongr; exact le_add_of_nonneg_right dist_nonneg)
  | @arc q z a _ Z x y r t i j ih =>
    have e := abs_le.mp (radial_lower (i.bounds hr).2.1 (j.bounds hr).2.1
      (angle ρ (Z.val.length x y)))
    rw [i.height_eq] at ih
    rw [j.height_eq,stepCost]
    by_cases e' : Z = Y <;> simp only [e',ite_true,ite_false] at e ih ⊢ <;> linarith

theorem height_bound (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (p q : Point S ρ) (Y : S) :
    height Y q - height Y p ≤ glued p q :=
  le_csInf (connected hr laws ne p q) (fun a ha =>
    sub_le_iff_le_add.mpr (by rw [add_comm]; exact Walk.height_bound hr ha Y))

theorem separated (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (hn : Z ≠ Y) :
    2*ρ ≤ glued (ρ := ρ) (.apex Y) (.apex Z) := by
  simpa [height,hn] using height_bound hr laws ne (.apex Y) (.apex Z) Y

theorem Coord.from_apex (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (i : Coord Y x r p) :
    glued (.apex Y) p = r := by
  apply le_antisymm
  · have e := (Walk.arc .start (.tip (i.bounds hr).1) i).upper hr
    rwa [zero_add,stepCost,polar_symm,polar_zero (i.bounds hr).2.1] at e
  have e := height_bound hr laws ne (.apex Y) p Y
  rw [i.height_eq] at e
  simpa [height] using e

theorem Coord.radial (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (i : Coord Y x r p) :
    glued p (.base x) = ρ-r := by
  obtain ⟨hx,_,hle⟩ := i.bounds hr
  apply le_antisymm
  · have e := (Walk.arc .start i (.rim hx)).upper hr
    rw [zero_add,stepCost,(laws Y).refl _ hx,angle,zero_div,min_eq_right pi_pos.le,
      polar_symm,polar_radial hle] at e
    exact e
  have e := height_bound hr laws ne p (.base x) Y
  rw [i.height_eq] at e
  simpa [height] using e

theorem apex_ball (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (h : glued (.apex Y) p < ρ) :
    ∃ x r, Coord Y x r p ∧ r < ρ := by
  have e := (height_bound hr laws ne (.apex Y) p Y).trans_lt h
  simp only [height,ite_true,sub_zero] at e
  cases p with
  | base => exact False.elim (lt_irrefl _ e)
  | apex Z =>
    by_cases he : Z = Y
    · subst Z
      obtain ⟨x,hx⟩ := ne Y
      exact ⟨x,0,.tip hx,by linarith⟩
    simp [he] at e
    linarith
  | inner Z x hx r h₁ h₂ =>
    by_cases he : Z = Y
    · subst Z; exact ⟨x,r,.inside hx r h₁ h₂,h₂⟩
    simp [he] at e
    linarith

end Engel.Cone
