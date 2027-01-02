module

public import Engel.RichStages
public import Engel.GeometricCovers

@[expose] public section

namespace Engel
open Bounds NC Subgroup

/-- Retain the positive actions when choosing the limit and the perfect
diagonal. A further quotient with the extension property can then be
chosen after the cover is given. -/
def MarkedSequence.RichTail {d : Scales} {p b : ℕ} (s : MarkedSequence d p b) : Prop :=
  ∀ i : ℕ, 0 < i → RichImage (s.Y i).G

theorem rich_iteration (d : Scales) (u b : ℕ) (r : Size)
    (sc : d.s = 10^27) (cap : d.U = (Bounds.U u:ℝ)) (cls : d.c = r.c)
    (lo : 2^(10^35 : ℕ) < u) (hi : u < 2^(3*(5*10^34) : ℕ))
    (classEq : r.c = c u) (countEq : d.R = R u)
    (S : Start u b) (rich : ∀ T : PositiveStage u b r, RichImage T.Y.G)
    (active : ∀ T : PositiveStage u b r, T.Y.Active d → ∃ Z, Nonempty (RegularStep T.Y Z u d r)) :
    ∃ s : MarkedSequence d r.p b, s.Later ∧ s.RichTail ∧ s.GeometricTail := by
  choose successor h using fun T => PositiveStage.step_exists classEq T (active T)
  let step := fun T => Classical.choice (h T)
  let T : ℕ → PositiveStage u b r :=
    Nat.rec (S.firstStage classEq) (fun _ U => U.advance classEq (step U))
  let Y : ℕ → Stage := fun i => Nat.casesOn (motive := fun _ => Stage) i S.Y (fun n => (T n).Y)
  have geo (i : ℕ) : Geometry (Y i) := by
    cases i with
    | zero => exact S.geo
    | succ n => exact (T n).geom
  let proper (i : ℕ) : ProperSpace (Y i).X := (geo i).proper
  let disc (i : ℕ) : ProperlyDiscontinuousSMul (Y i).G (Y i).X := (geo i).discrete
  let f : ∀ i, (Y i).G →* (Y (i+1)).G := fun i =>
    Nat.casesOn (motive := fun n => (Y n).G →* (Y (n+1)).G) i S.f (fun n => (step (T n)).f)
  let A : ∀ i, ConeAction (Y i) (Y (i+1)) (f i) (invEps u) (10^35) := fun i =>
    Nat.casesOn (motive := fun n => ConeAction (Y n) (Y (n+1)) (f n) (invEps u) (10^35))
      i S.cone (fun n => (step (T n)).cone)
  have base (i) : (A i).project ((A i).base (Y i).base) = (Y (i+1)).base := by
    cases i with
    | zero => exact S.base
    | succ n => exact (step (T n)).base
  have ch (i) : (A i).Chords := by
    cases i with
    | zero => exact S.chords
    | succ n => exact (step (T n)).chords
  have kill (i) (a) (ha : ¬ IsOfFinOrder a) (t) (st : (Y i).Stable a t) (le : t ≤ 10^31) :
      IsOfFinOrder (f i a) := by
    cases i with
    | zero => exact ((S.no_short a ha t st).not_ge le).elim
    | succ n => exact (step (T n)).kill a ha t st le
  have tree (a t) (st : (Y 0).Stable a t) (pos : 0 < t) : d.s/100 ≤ t := by
    rw [sc]
    exact S.tree_bound a t st pos
  have result := geometric_assembly d u b r sc cap cls lo hi classEq countEq Y
    (fun i => (geo i).cover) (fun i => (geo i).segments) (fun i => (geo i).hyperbolic)
    f A base S.q S.onto S.seed S.free tree S.first S.tips (S.geo.initial_bound S.free S.gap u)
    ch (by rintro (_|i) hi; exact (Nat.lt_irrefl _ hi).elim; exact (step (T i)).radii)
    (by rintro (_|i) hi; exact (Nat.lt_irrefl _ hi).elim; exact (step (T i)).axes)
    (by rintro (_|i) hi; exact (Nat.lt_irrefl _ hi).elim; exact (step (T i)).models)
    (by rintro (_|i) hi; exact (Nat.lt_irrefl _ hi).elim; exact (step (T i)).lengths)
    (by rintro (_|i) hi; exact (Nat.lt_irrefl _ hi).elim; exact (step (T i)).empty)
    kill (by rintro (_|i) hi; exact (Nat.lt_irrefl _ hi).elim; exact (step (T i)).selects)
  obtain ⟨⟨s,l,e⟩,_⟩ := result
  refine ⟨s,l,?_,?_⟩
  · unfold MarkedSequence.RichTail
    rw [e]
    rintro (_|i) h
    · exact (lt_irrefl _ h).elim
    exact rich (T i)
  unfold MarkedSequence.GeometricTail
  rw [e]
  rintro (_|i) h
  · exact (lt_irrefl _ h).elim
  exact ⟨(T i).geom,(T i).non_elementary⟩

namespace Bounds

theorem rich_at (u b : ℕ) (lo : 2^(10^35 : ℕ) < u)
    (hi : u < 2^(3*(5*10^34) : ℕ)) (S : Start u b)
    (rich : ∀ r : Size, r.c = c u → P u < r.p →
      ∀ T : PositiveStage u b r, RichImage T.Y.G)
    (fill : ∀ r : Size, r.c = c u → P u < r.p →
      ∀ T : PositiveStage u b r, T.Y.Active (make u lo hi) →
        ∃ Z, Nonempty (RegularStep T.Y Z u (make u lo hi) r))
    (p : ℕ) (hp : p.Prime) (h : P u < p) :
    ∃ s : MarkedSequence (make u lo hi) p b, s.Later ∧ s.RichTail ∧ s.GeometricTail := by
  let r : Size := ⟨c u,p,(show 2 ≤ 12 by decide).trans (large u lo),hp,
    (Nat.le_add_left _ _).trans_lt h⟩
  exact rich_iteration (make u lo hi) u b r rfl rfl rfl lo hi rfl rfl S
    (rich r rfl h) (fill r rfl h)

theorem rich_stages (p : LargePrime (P F)) :
    ∃ s : MarkedSequence scales p.val (blocks F), s.Later ∧ s.RichTail ∧ s.GeometricTail := by
  obtain ⟨S⟩ := first_start
  exact rich_at F (blocks F) radius.1 radius.2 S (fun _ h t T => T.rich h t)
    active_fillings p.val p.property.1 p.property.2

noncomputable def series (p : LargePrime (P F)) := (rich_stages p).choose

theorem series_tail (p : LargePrime (P F)) :
    (series p).Later ∧ (series p).RichTail ∧ (series p).GeometricTail :=
  (rich_stages p).choose_spec

end Bounds
end Engel
