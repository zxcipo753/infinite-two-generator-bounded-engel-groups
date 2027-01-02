module

public import Engel.ConeMetric

@[expose] public section

/-! A truncated distance function certifies the base cost of a crossing
even for walks using arbitrarily many interior cone points. -/
namespace Engel.Cone
open scoped Classical
open Metric

variable {X : Type} [MetricSpace X] {D ρ d r : ℝ} {S : Set (Piece X D)}
  {Y Z : S} {x : X} {p : Point S ρ}

noncomputable def potential (Y : S) (d : ℝ) : Point S ρ → ℝ
  | .base x => ρ + min d (infDist x Y.val.carrier)
  | .apex Z => if Z = Y then 0 else 2*ρ + d
  | .inner Z _ _ r _ _ => if Z = Y then r else 2*ρ + d - r

theorem Coord.potential_eq (hd : 0 ≤ d)
    (lower : ∀ Z : S, Z ≠ Y → ∀ x ∈ Z.val.carrier, ∀ y ∈ Y.val.carrier, d ≤ dist x y)
    (hne : Y.val.carrier.Nonempty) (i : Coord Z x r p) :
    potential Y d p = if Z = Y then r else 2*ρ+d-r := by
  cases i with
  | tip => simp [potential]
  | inside => rfl
  | rim hx =>
    rw [potential]
    by_cases h : Z = Y
    · subst Z
      simp [infDist_zero_of_mem hx,hd]
    have b : d ≤ infDist x Y.val.carrier := by
      by_contra! lt
      obtain ⟨y,hy,hlt⟩ := (infDist_lt_iff hne).mp lt
      exact hlt.not_ge (lower Z h x hx y hy)
    rw [ite_eq_right h,min_eq_left b]
    ring

theorem apex_gap (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (hd : 0 ≤ d)
    (lower : ∀ Y Z : S, Z ≠ Y → ∀ x ∈ Z.val.carrier, ∀ y ∈ Y.val.carrier, d ≤ dist x y)
    (hn : Z ≠ Y) : 2*ρ+d ≤ glued (ρ := ρ) (.apex Y) (.apex Z) := by
  have bound (p : Point S ρ) (a : ℝ) (h : Walk (.apex Y) p a) : potential Y d p ≤ a := by
    induction h with
    | start => simp [potential]
    | @flat x a _ y ih =>
      simp only [potential] at ih ⊢
      have ht := infDist_le_infDist_add_dist (s := Y.val.carrier) (x := y) (y := x)
      rcases le_total d (infDist x Y.val.carrier) with h|h
      · rw [min_eq_left h] at ih
        linarith [min_le_left d (infDist y Y.val.carrier),dist_nonneg (x := x) (y := y)]
      rw [min_eq_right h] at ih
      linarith [min_le_right d (infDist y Y.val.carrier),dist_comm x y]
    | @arc q z a _ W x y r t i j ih =>
      have e := abs_le.mp (radial_lower (i.bounds hr).2.1 (j.bounds hr).2.1
        (angle ρ (W.val.length x y)))
      rw [i.potential_eq hd (lower Y) (ne Y)] at ih
      rw [j.potential_eq hd (lower Y) (ne Y),stepCost]
      by_cases h : W = Y <;> simp only [h,ite_true,ite_false] at e ih ⊢ <;> linarith
  apply le_csInf (connected hr laws ne _ _)
  intro a ha
  simpa only [potential,ite_eq_right hn] using bound _ a ha

theorem descend (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (seg : Segments X)
    (z : X) (hx : x ∈ Y.val.carrier) (hr₀ : 0 < r) (hr₁ : r < ρ) :
    ∃ u : Point S ρ, glued u (.base z) ≤ r ∧
      glued (.apex Y) u ≤ ρ + dist z x - r := by
  by_cases h : r ≤ dist z x
  · obtain ⟨u,_,hu,hx'⟩ := seg z x r hr₀.le h
    refine ⟨.base u,?_,?_⟩
    · simpa only [zero_add,dist_comm u z,hu] using
        (Walk.flat (ρ := ρ) (S := S) (x := u) .start z).upper hr
    apply (glued_triangle hr laws ne _ (.base x) _).trans
    rw [Coord.from_apex hr laws ne (.rim hx)]
    have l := (Walk.flat (ρ := ρ) (S := S) (x := x) .start u).upper hr
    linarith [dist_comm x u]
  let t := ρ + dist z x - r
  have pos : 0 < t := by unfold t; linarith [dist_nonneg (x := z) (y := x)]
  have lt : t < ρ := by unfold t; linarith
  have i : Coord (ρ := ρ) Y x t (.inner Y x hx t pos lt) := .inside hx t pos lt
  refine ⟨_,?_,(i.from_apex hr laws ne).le⟩
  apply (glued_triangle hr laws ne _ (.base x) _).trans
  rw [i.radial hr laws ne]
  have l := (Walk.flat (ρ := ρ) (S := S) (x := x) .start z).upper hr
  unfold t
  linarith [dist_comm x z]

end Engel.Cone
