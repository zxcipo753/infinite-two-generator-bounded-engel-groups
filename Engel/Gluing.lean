module

public import Engel.Polar

@[expose] public section

/-! Gluing along the sphere of radius ρ. A walk can change pieces at any
base point and can use arbitrary radii and the common apex of a cone. -/
namespace Engel.Cone
open Real

variable {X : Type} [MetricSpace X] {D ρ : ℝ} {S : Set (Piece X D)}

structure LengthLaws (Y : Piece X D) : Prop where
  refl : ∀ x ∈ Y.carrier, Y.length x x = 0
  symm : ∀ x ∈ Y.carrier, ∀ y ∈ Y.carrier, Y.length x y = Y.length y x
  tri : ∀ x ∈ Y.carrier, ∀ y ∈ Y.carrier, ∀ z ∈ Y.carrier,
    Y.length x z ≤ Y.length x y + Y.length y z

inductive Point (S : Set (Piece X D)) (ρ : ℝ) where
  | base (x : X)
  | apex (Y : S)
  | inner (Y : S) (x : X) (hx : x ∈ Y.val.carrier) (r : ℝ) (hr : 0 < r) (hρ : r < ρ)

/-- At the rim the same point may be in several cones. At zero any
direction on this piece describes the same apex. -/
inductive Coord (Y : S) (x : X) : ℝ → Point S ρ → Prop where
  | rim (hx : x ∈ Y.val.carrier) : Coord Y x ρ (.base x)
  | tip (hx : x ∈ Y.val.carrier) : Coord Y x 0 (.apex Y)
  | inside (hx : x ∈ Y.val.carrier) (r : ℝ) (hr : 0 < r) (hρ : r < ρ) :
    Coord Y x r (.inner Y x hx r hr hρ)

noncomputable def stepCost (ρ : ℝ) (Y : S) (x : X) (r : ℝ) (y : X) (t : ℝ) :=
  polar r t (angle ρ (Y.val.length x y))

inductive Walk (p : Point S ρ) : Point S ρ → ℝ → Prop where
  | start : Walk p p 0
  | flat {x a} (h : Walk p (.base x) a) (y : X) : Walk p (.base y) (a + dist x y)
  | arc {q z a} (h : Walk p q a) {Y : S} {x y : X} {r t : ℝ}
      (i : Coord Y x r q) (j : Coord Y y t z) :
    Walk p z (a + stepCost ρ Y x r y t)

noncomputable def glued (p q : Point S ρ) := sInf {a | Walk p q a}

variable {o x y z : X} {a b r t : ℝ} {p q : Point S ρ} {Y : S}

theorem Coord.bounds (h : Coord Y x r p) (hr : 1 ≤ ρ) :
    x ∈ Y.val.carrier ∧ 0 ≤ r ∧ r ≤ ρ := by
  cases h with
  | rim hx => exact ⟨hx,by linarith,le_rfl⟩
  | tip hx => exact ⟨hx,le_rfl,by linarith⟩
  | inside hx _ h₁ h₂ => exact ⟨hx,h₁.le,h₂.le⟩

theorem step_triangle (hr : 1 ≤ ρ) (laws : LengthLaws Y.val)
    (hz : z ∈ Y.val.carrier) (i : Coord Y x r p) (j : Coord Y y t q) :
    stepCost ρ Y z ρ y t ≤ stepCost ρ Y z ρ x r + stepCost ρ Y x r y t := by
  obtain ⟨hx,h₁,_⟩ := i.bounds hr
  obtain ⟨hy,h₂,_⟩ := j.bounds hr
  have hu := dist_nonneg.trans (Y.val.lower _ hz _ hx)
  have hv := dist_nonneg.trans (Y.val.lower _ hx _ hy)
  have hw := dist_nonneg.trans (Y.val.lower _ hz _ hy)
  exact polar_triangle (by linarith) h₁ h₂ (min_le_left _ _) (min_le_left _ _)
    (angle_nonneg hr hw) (min_le_left _ _)
    (angle_triangle hr hu hv (laws.tri _ hz _ hx _ hy))

/-- A path ending off the base retains only its last radial or oblique
step from the base. The second field allows any representative of the
endpoint, including arbitrary changes of direction at an apex. -/
structure Reduced (S : Set (Piece X D)) (ρ : ℝ) (o : X) (p : Point S ρ) (b : ℝ) : Prop where
  base : ∀ x, p = .base x → ∃ a, Chain S ρ o x a ∧ a ≤ b
  cone : ∀ (Y : S) (y : X) (t : ℝ), Coord Y y t p →
    ∃ z ∈ Y.val.carrier, ∃ a, Chain S ρ o z a ∧ a + stepCost ρ Y z ρ y t ≤ b

theorem reduce_base (laws : ∀ Y : S, LengthLaws Y.val)
    (h : Chain S ρ o x a) (ha : a ≤ b) : Reduced S ρ o (.base x) b := by
  constructor
  · rintro _ he
    cases he
    exact ⟨a,h,ha⟩
  intro Y y t i
  cases i with
  | rim hx =>
    refine ⟨_,hx,a,h,?_⟩
    have e : angle ρ (Y.val.length x x) = 0 := by
      rw [(laws Y).refl _ hx,angle,zero_div,min_eq_right pi_pos.le]
    rwa [stepCost,e,polar_radial le_rfl,sub_self,add_zero]

theorem reduce_arc (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (h : Reduced S ρ o p b) (i : Coord Y x r p) (j : Coord Y y t q) :
    Reduced S ρ o q (b + stepCost ρ Y x r y t) := by
  obtain ⟨z,hz,a,ha,he⟩ := h.cone Y x r i
  have k : a + stepCost ρ Y z ρ y t ≤ b + stepCost ρ Y x r y t := by
    linarith [step_triangle hr (laws Y) hz i j]
  cases j with
  | rim hy =>
    rw [stepCost,polar_equal hr (dist_nonneg.trans (Y.val.lower _ hz _ hy))] at k
    exact reduce_base laws (ha.cone Y.property hz hy) k
  | tip hy =>
    refine ⟨(fun _ heq => by cases heq),?_⟩
    intro W u d h'
    cases h' with
    | tip hu =>
      refine ⟨z,hz,a,ha,?_⟩
      have hp : 0 ≤ ρ := by linarith
      rw [stepCost,polar_zero hp] at k
      rwa [stepCost,polar_zero hp]
  | inside hy t ht ht' =>
    refine ⟨(fun _ heq => by cases heq),?_⟩
    intro W u d h'
    cases h'
    exact ⟨z,hz,a,ha,k⟩

theorem Walk.reduce (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (h : Walk (.base o) p b) : Reduced S ρ o p b := by
  induction h with
  | start => exact reduce_base laws .start le_rfl
  | flat _ y ih =>
    obtain ⟨_,ha,hb⟩ := ih.base _ rfl
    exact reduce_base laws (ha.base y) (by gcongr)
  | arc _ i j ih => exact reduce_arc hr laws ih i j

theorem Chain.walk (hr : 1 ≤ ρ) (h : Chain S ρ o x a) :
    Walk (S := S) (ρ := ρ) (.base o) (.base x) a := by
  induction h with
  | start => exact .start
  | base _ y ih => exact .flat ih y
  | @cone _ _ _ _ Y f hx hy ih =>
    have e := Walk.arc ih (Y := ⟨Y,f⟩) (.rim hx) (.rim hy)
    rwa [stepCost,polar_equal hr (dist_nonneg.trans (Y.lower _ hx _ hy))] at e

theorem Walk.nonneg (hr : 1 ≤ ρ) (h : Walk p q a) : 0 ≤ a := by
  induction h with
  | start => exact le_rfl
  | flat _ _ ih => exact add_nonneg ih dist_nonneg
  | arc _ i j ih =>
    exact add_nonneg ih (polar_pos (i.bounds hr).2.1 (j.bounds hr).2.1 _)

theorem Walk.upper (hr : 1 ≤ ρ) (h : Walk p q a) : glued p q ≤ a :=
  csInf_le ⟨0,fun _ he => Walk.nonneg hr he⟩ h

theorem glued_base (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val) (x y : X) :
    glued (S := S) (ρ := ρ) (.base x) (.base y) = dot S ρ x y := by
  have h : Chain S ρ x y (0 + dist x y) := .base .start y
  apply le_antisymm
  · exact le_csInf ⟨_,h⟩ (fun _ hw => (Chain.walk hr hw).upper hr)
  apply le_csInf ⟨_,h.walk hr⟩
  intro b hb
  obtain ⟨a,ha,he⟩ := (Walk.reduce hr laws hb).base y rfl
  exact (dot_le ha hr).trans he

theorem glued_chord (hr : 1 ≤ ρ) (hd : 0 < D) (hs : D ≤ 1/1000)
    (hyp : Hyperbolic X D) (seg : Segments X) (laws : ∀ Y : S, LengthLaws Y.val)
    {B : ℝ} (hb : 1 ≤ B)
    (hy : glued (S := S) (ρ := ρ) (.base o) (.base y) ≤ B)
    (hw : dist o x + dist x y = dist o y) :
    glued (S := S) (ρ := ρ) (.base o) (.base x) ≤ 4 * B := by
  rw [glued_base hr laws] at hy ⊢
  exact four_bound hr hd hs hyp seg hb hy hw

end Engel.Cone
