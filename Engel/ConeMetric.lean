module

public import Engel.LocalCone

@[expose] public section

namespace Engel.Cone
open Real

variable {X : Type} [MetricSpace X] {D ρ r t : ℝ} {S : Set (Piece X D)}
  {p q : Point S ρ} {Y : S} {x y : X}

theorem Coord.unique (hr : 1 ≤ ρ) (i : Coord Y x r p) (j : Coord Y x r q) : p = q := by
  cases i <;> cases j <;> first | rfl | exfalso; linarith

theorem zero_arc (hr : 1 ≤ ρ) (i : Coord Y x r p) (j : Coord Y y t q)
    (e : stepCost ρ Y x r y t = 0) : p = q := by
  obtain ⟨hx,h₁,_⟩ := i.bounds hr
  obtain ⟨hy,h₂,_⟩ := j.bounds hr
  have lt : |r-t| ≤ stepCost ρ Y x r y t := radial_lower h₁ h₂ _
  obtain rfl : r = t := sub_eq_zero.mp (abs_nonpos_iff.mp (lt.trans_eq e))
  rcases h₁.eq_or_lt with h|h
  · subst r
    cases i <;> cases j <;> first | rfl | exfalso; linarith
  by_cases he : x = y
  · subst y; exact i.unique hr j
  have hu := (dist_pos.mpr he).trans_le (Y.val.lower _ hx _ hy)
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have ha : 0 < angle ρ (Y.val.length x y) := lt_min pi_pos (div_pos hu hs)
  have hb : angle ρ (Y.val.length x y) ≤ π := min_le_left _ _
  have hp := mul_pos (sinh_pos_iff.mpr h) (sin_pos_of_pos_of_lt_pi
    (show 0 < angle ρ (Y.val.length x y) / 2 by linarith) (by linarith))
  rw [← cone_formula hr i j,e,zero_div,sinh_zero] at hp
  exact False.elim (lt_irrefl _ hp)

theorem zero_inner (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (i : Coord Y x r p) (h : r < ρ)
    (e : glued p q = 0) : p = q := by
  have lt : glued p q < ρ-r := by linarith
  obtain ⟨a,ha,he⟩ := exists_lt_of_csInf_lt (connected hr laws ne p q) lt
  obtain ⟨y,t,j,_,_⟩ := Walk.short hr (laws Y) i ha he
  exact zero_arc hr i j ((local_cone hr (laws Y) i j lt).symm.trans e)

theorem base_injective (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty)
    (e : glued (S := S) (ρ := ρ) (.base x) q = 0) : .base x = q := by
  cases q with
  | base y =>
    rw [glued_base hr laws] at e
    have h := dot_comparison hr (show dot S ρ x y < 2*ρ by linarith)
    rw [e,zero_div,sinh_zero,mul_zero] at h
    rw [dist_eq_zero.mp (le_antisymm h dist_nonneg)]
  | apex Y =>
    obtain ⟨y,hy⟩ := ne Y
    exact (zero_inner hr laws ne (.tip hy) (by linarith) ((glued_symm hr laws _ _).trans e)).symm
  | inner Y y hy t h₁ h₂ =>
    exact (zero_inner hr laws ne (.inside hy t h₁ h₂) h₂ ((glued_symm hr laws _ _).trans e)).symm

@[instance_reducible]
noncomputable def gluedMetric (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) : MetricSpace (Point S ρ) where
  dist := glued
  dist_self p := le_antisymm (Walk.upper hr .start)
    (le_csInf ⟨_,Walk.start⟩ (fun _ h => Walk.nonneg hr h))
  dist_comm := glued_symm hr laws
  dist_triangle := glued_triangle hr laws ne
  eq_of_dist_eq_zero := by
    intro p q e
    cases p with
    | base x => exact base_injective hr laws ne e
    | apex Y =>
      obtain ⟨x,hx⟩ := ne Y
      exact zero_inner hr laws ne (.tip hx) (by linarith) e
    | inner Y x hx r h₁ h₂ => exact zero_inner hr laws ne (.inside hx r h₁ h₂) h₂ e

theorem pieces_nonempty {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (Y : pieces D F h) : Y.val.carrier.Nonempty := by
  obtain ⟨Y,⟨C,rfl⟩⟩ := Y
  exact (h C.val C.property).nonempty

@[instance_reducible]
noncomputable def coneOff (hr : 1 ≤ ρ) {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C) :
    MetricSpace (Point (pieces D F h) ρ) :=
  gluedMetric hr (pieces_laws h) (pieces_nonempty h)

theorem coneOff_dist (hr : 1 ≤ ρ) {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (x y : X) :
    letI := coneOff hr h
    dist (Point.base (S := pieces D F h) (ρ := ρ) x) (.base y) = baseDistance ρ D F h x y :=
  rfl

end Engel.Cone
