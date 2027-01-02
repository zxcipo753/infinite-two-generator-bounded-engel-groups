module

public import Engel.StageInduction

@[expose] public section

namespace Engel
open Subgroup Bounds NC

/-- The initial tree and its exceptional first quotient. -/
structure Start (u b : ℕ) where
  Y : Stage
  Z : Stage
  geo : Geometry Y
  next : Geometry Z
  q : Words →* Y.G
  onto : Function.Surjective q
  seed : ∃ w, q w ≠ 1 ∧ Y.disp (q w) Y.base ≤ 2*10^31
  short : ∀ j, Y.disp (q (FreeGroup.of j)) Y.base ≤ 2*10^31
  free : ∀ a : Y.G, IsOfFinOrder a → a = 1
  gap : ∀ a t, Y.Stable a t → 0 < t → 10^31 < t
  f : Y.G →* Z.G
  cone : ConeAction Y Z f (invEps u) (10^35)
  base : cone.project (cone.base Y.base) = Z.base
  chords : cone.Chords
  first : ∀ j, f (q (initial j b)) = 1
  tips : ∀ v : cone.nodes, ∀ g : Z.G, g • v.val = v.val → g = 1

variable {u b : ℕ} {r : Size} {d : Scales}

namespace Start
variable (S : Start u b)

theorem no_short (a) (inf : ¬ IsOfFinOrder a) (t) (st : S.Y.Stable a t) : 10^31 < t := by
  have := S.geo.proper
  have := S.geo.discrete
  obtain ⟨v,hv,h⟩ := Stage.positive_length S.geo.cover S.geo.segments S.geo.hyperbolic
    (by norm_num) inf
  exact (S.gap a v h hv).trans_eq (tendsto_nhds_unique (h S.Y.base) (st S.Y.base))

theorem tree_bound (a t) (h : S.Y.Stable a t) (ht : 0 < t) :
    (10:ℝ)^27/100 ≤ t := by linarith [S.gap a t h ht]

noncomputable def firstStage (cls : r.c = c u) : PositiveStage u b r := by
  have := S.geo.proper
  have := S.geo.discrete
  have := S.next.proper
  have := S.next.discrete
  have bound := S.geo.initial_bound S.free S.gap u
  have initial : Retained S.Y u r := Retained.start S.geo.cover S.geo.segments
    S.geo.hyperbolic S.q S.onto S.tree_bound S.free bound
  have free := S.cone.initial_torsion S.free S.tips S.next.segments S.next.hyperbolic
    (b := 10^15) (by norm_num) (by norm_num) (by norm_num)
  have gen := S.cone.epi.comp S.onto
  have ret := initial.advance cls S.cone S.geo.cover S.geo.segments S.geo.hyperbolic
    S.next.cover S.next.segments S.next.hyperbolic S.chords (.inl free) (S.f.comp S.q) gen
  refine ⟨S.Z,S.next,ret,S.f.comp S.q,gen,S.first,
    fun j => (mark_control S.cone S.base S.q _ (S.short j)).1,?_,
    S.cone.restore_length S.next.segments S.next.hyperbolic
      (fun a ha t st le => ((S.no_short a ha t st).not_ge le).elim),?_⟩
  · obtain ⟨w,hw,h⟩ := S.seed
    have k := mark_control S.cone S.base S.q w h
    exact ⟨w,k.2 hw,k.1⟩
  intro g x
  by_cases hg : IsOfFinOrder g
  · rw [free g hg,one_pow]; linarith
  linarith [Stage.infinite_square S.next.cover S.next.segments S.next.hyperbolic ret.width hg x]

end Start

/-- A local existence principle, with no sequence of groups, limit
or prefix estimates in its hypotheses. Empty steps are constructed by
rescaling. The nonempty local existence assertion remains to be proved. -/
theorem local_iteration (d : Scales) (u b : ℕ) (r : Size)
    (sc : d.s = 10^27) (cap : d.U = (Bounds.U u:ℝ)) (cls : d.c = r.c)
    (lo : 2^(10^35 : ℕ) < u) (hi : u < 2^(3*(5*10^34) : ℕ))
    (classEq : r.c = c u) (countEq : d.R = R u)
    (S : Start u b)
    (active : ∀ T : PositiveStage u b r, T.Y.Active d → ∃ Z, Nonempty (RegularStep T.Y Z u d r)) :
    (∃ s : MarkedSequence d r.p b, s.Later) ∧
    ∀ k ≥ d.index, Infinite (B k r.p) ∧ Monoid.exponent (B k r.p) = r.p ∧
      (OrderClasses (B k r.p) r.p).Infinite ∧
      ∃ (G : Type) (_ : Group G) (j : B k r.p →* G), Function.Surjective j ∧
        closure (Set.range (j ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = r.p := by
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
  obtain ⟨⟨s,l,_⟩,_,_,main⟩ := result
  exact ⟨⟨s,l⟩,main⟩

end Engel
