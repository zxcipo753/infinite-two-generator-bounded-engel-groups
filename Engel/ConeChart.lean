module

public import Engel.ConeAction

@[expose] public section

namespace Engel.ConeAction
open Subgroup Real
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

noncomputable def vertex (v : A.nodes) : A.V := Classical.choose v.property
theorem vertex_spec (v : A.nodes) : A.vertex v ∈ A.apex ∧ A.project (A.vertex v) = v.val :=
  Classical.choose_spec v.property

noncomputable def groupAt (v : A.nodes) := MulAction.stabilizer Y.G (A.vertex v)

theorem approx (v : A.nodes) (x : Z.X) {s : ℝ} (hs : 0 < s) :
    ∃ w, A.project w = x ∧ dist w (A.vertex v) ≤ dist x v.val + s := by
  obtain ⟨u,rfl⟩ := A.quotient.onto x
  have h : ¬ ∀ k : f.ker, dist (A.project u) v.val+s ≤ dist (A.vertex v) (k • u) := by
    intro t
    have e := (A.quotient.lower _ _ _).mpr t
    rw [(A.vertex_spec v).2,dist_comm v.val] at e
    linarith
  push Not at h
  obtain ⟨k,hk⟩ := h
  exact ⟨k • u,A.quotient.orbit k u,(dist_comm _ _).trans_le hk.le⟩

theorem separated_up (v : A.nodes) (g : Y.G) (out : g ∉ A.groupAt v) :
    2*ρ ≤ dist (A.vertex v) (g • A.vertex v) :=
  A.apart _ (A.vertex_spec v).1 _ (A.invariant g _ (A.vertex_spec v).1)
    (fun h => out h.symm)

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

/-- The exterior radius uses b, while the test movements may use a
smaller scale s. This distinction is needed for the string argument. -/
noncomputable def exterior (hl : 0 < L) {b : ℕ} (hb : 0 < b)
    (big : 1000*(b:ℝ) ≤ ρ) {s : ℝ} (le : 8*s ≤ 10*b) :
    Exterior Y Z f s (L*Bounds.cutoff b) where
  V := A.V
  metric := A.metric
  act := A.act
  iso := A.iso
  project := A.project
  onto := A.quotient.onto
  equiv := A.equiv
  epi := A.epi
  fiber := A.fibers
  exterior := A.outside b
  interior := by
    intro z h
    obtain ⟨F,fin,sub⟩ := A.inside (by exact_mod_cast hb : 0 < (b:ℝ)) h
    exact ⟨F,fin,fun a ha => sub _ (ha.trans le)⟩
  ball := fun _ hv _ h => A.neighborhood (Nat.cast_nonneg _) big hv (h.trans le)
  separation := fun _ hv k eq ne =>
    le_trans (by linarith [Nat.cast_nonneg b (α := ℝ)] : 30*s ≤ 200*(b:ℝ))
      (A.outside_gap (Nat.cast_nonneg _) big hv k eq ne)
  radial := by
    intro v hv
    obtain ⟨u,hu⟩ := A.radial_estimate hl hb big v hv
    exact ⟨u,fun a ha => hu _ (ha.trans le)⟩

theorem centers (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    {s : ℝ} (le : 8*s ≤ 10*b) {D : ℝ} (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (scale : 4*D ≤ L*(2*s)) : (A.exterior hl hb big le).Centers := by
  apply Exterior.centers_of_base _ seg hyp A.base
    (fun x => A.base_exterior _ (Nat.cast_nonneg _) x)
  intro g x h
  change dist (A.base x) (g • A.base x) ≤ _
  rw [← A.action]
  exact le_of_mul_le_mul_left ((A.short x (g • x)).trans (h.trans scale)) hl

/-- The loxodromic length condition of Proposition 6.1, in unscaled
units. LocalOld refers only to finite groups in the upstairs stabilizer. -/
def LengthFloor : Prop :=
  ∀ v, ∀ g ∈ A.groupAt v, LocalOld f (A.groupAt v) {f g} → ¬ IsOfFinOrder g →
    ∃ t, Y.Stable g t ∧ L*(10*π*sinh ρ) ≤ t

noncomputable def charts (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    {s : ℝ} (le : 8*s ≤ 10*b) (hs : 0 < s)
    (small : 2*Bounds.cutoff b < 10*π*sinh ρ)
    (lift : ∀ v, LocalLifts f (A.groupAt v)) (floor : A.LengthFloor) :
    (A.exterior hl hb big le).Apices where
  nodes := A.nodes
  R := ρ-100*b
  positive := by
    have pos : 0 < (b:ℝ) := by positivity
    linarith
  outside_iff _ := Iff.rfl
  apart v w ne := (by linarith [Nat.cast_nonneg b (α := ℝ)] :
    2*(ρ-100*b)+20*s ≤ 2*ρ).trans (A.separated v w ne)
  short := Cone.quotient_short A.quotient
  top := A.vertex
  projects v := (A.vertex_spec v).2
  approx v x := A.approx v x hs
  E := A.groupAt
  separate v g out := (by linarith [Nat.cast_nonneg b (α := ℝ)] :
    2*(ρ-100*b)+20*s ≤ 2*ρ).trans (A.separated_up v g out)
  local_lifts := lift
  gap := by
    intro v g hg old inf x
    obtain ⟨t,ht,low⟩ := floor v g hg old inf
    rw [← mul_assoc,mul_comm (2:ℝ) L,mul_assoc]
    exact (mul_lt_mul_of_pos_left small hl).trans_le (low.trans (Stage.stable_le ht x))

end Engel.ConeAction
