module

public import Engel.ConeSymmetry
public import Engel.Covering
public import Engel.OrbitAction
public import Engel.ConeAction

@[expose] public section

namespace Engel.Cone
open Subgroup
variable {Y : Stage} {X : Type} [MetricSpace X] [MulAction Y.G X]
    {L ρ D : ℝ} {F : Set (Set X)}

/-- Construct the cone action using the literal quotient by N. The base X
is in rescaled units. The displacement estimate for N is the input from
the rotation theorem. No downstairs metric, group or action is supplied. -/
theorem construct (hr : 1 ≤ ρ) (hl : 0 < L)
    (h : ∀ C ∈ F, Strong D C) (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (iso : ∀ (g : Y.G) (x y : X), dist (g • x) (g • y) = dist x y)
    (φ : Y.X → X) (onto : Function.Surjective φ)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (N : Subgroup Y.G) [N.Normal]
    (kernel : ∀ p : Point (pieces D F h) ρ, ∀ t ≥ (0:ℝ),
      (∀ W, t ≤ glued p (.apex W)) → ∀ g ∈ N, g ≠ 1 →
      min (2*t) (ρ/5) ≤ glued p (rotate h inv g p)) :
    ∃ (Z : Stage) (f : Y.G →* Z.G) (A : ConeAction Y Z f L ρ)
      (ι : Point (pieces D F h) ρ ≃ A.V),
      f.ker = N ∧ (∀ u v, dist (ι u) (ι v) = glued u v) ∧
      (∀ g u, ι (rotate h inv g u) = g • ι u) ∧
      (∀ x, A.base x = ι (.base (φ x))) ∧
      A.apex = Set.range (fun W => ι (.apex W)) ∧
      IsCoveringMapOn A.project A.nodesᶜ := by
  let V := Point (pieces D F h) ρ
  let m : MetricSpace V := coneOff hr h
  let a : MulAction Y.G V := coneAction h inv ρ
  let f := QuotientGroup.mk' N
  have epi : Function.Surjective f := QuotientGroup.mk'_surjective N
  have ker : f.ker = N := QuotientGroup.ker_mk' N
  let S : Set V := Set.range Point.apex
  have isom : ∀ (g : Y.G) (u v : V), dist (g • u) (g • v) = dist u v :=
    rotate_iso h inv iso hr
  have preserve : ∀ g : Y.G, ∀ u ∈ S, g • u ∈ S := by
    rintro g _ ⟨W,rfl⟩
    exact ⟨translate h inv g W,rfl⟩
  have apart : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2*ρ ≤ dist u v := by
    rintro _ ⟨U,rfl⟩ _ ⟨W,rfl⟩ neq
    exact separated hr (pieces_laws h) (pieces_nonempty h)
      (fun e => neq (congrArg Point.apex e.symm))
  have gap (u : V) (t : ℝ) (ht : 0 ≤ t) (hw : ∀ v ∈ S, t ≤ dist u v)
      (k : f.ker) (nk : k ≠ 1) : min (2*t) (ρ/5) ≤ dist u (k • u) :=
    kernel u t ht (fun W => hw _ ⟨W,rfl⟩) k.val ((SetLike.ext_iff.mp ker _).mp k.property) (fun e => nk (Subtype.ext e))
  have pos : 0 < ρ := by linarith
  have discrete := discrete_moves pos (fun k : f.ker => preserve k.val) apart gap
  let Z := Orbit.stage epi isom discrete (.base (φ Y.base))
  let q : V → Z.X := Orbit.proj f.ker
  have Q : QuotientMetric f.ker V Z.X q := Orbit.quotient (fun k => isom k.val) discrete
  have fiber {u v : V} : q u = q v → ∃ k : f.ker, k • v = u :=
    (Orbit.eq u v).mp
  let B : Y.X → V := fun x => .base (φ x)
  have rim (x : Y.X) : ∀ v ∈ S, ρ ≤ dist (B x) v := by
    rintro _ ⟨W,rfl⟩
    by_contra! small
    rw [dist_comm] at small
    obtain ⟨_,_,i,t⟩ := apex_ball hr (pieces_laws h) (pieces_nonempty h)
      (show glued (.apex W) (Point.base (φ x)) < ρ from small)
    cases i
    exact lt_irrefl _ t
  have radial (v : V) : (∃ x, B x = v) ∨
      ∃ w ∈ S, ∃ x, dist v w + dist v (B x) = ρ := by
    cases v with
    | base x =>
      obtain ⟨y,rfl⟩ := onto x
      exact Or.inl ⟨y,rfl⟩
    | apex W =>
      obtain ⟨x,hx⟩ := pieces_nonempty h W
      obtain ⟨y,rfl⟩ := onto x
      refine Or.inr ⟨_,⟨W,rfl⟩,y,?_⟩
      rw [dist_self,zero_add]
      exact Coord.from_apex hr (pieces_laws h) (pieces_nonempty h) (.rim hx)
    | inner W x hx r u t =>
      obtain ⟨y,rfl⟩ := onto x
      refine Or.inr ⟨_,⟨W,rfl⟩,y,?_⟩
      rw [dist_comm]
      have i : Coord (ρ := ρ) W (φ y) r (.inner W (φ y) hx r u t) := .inside hx r u t
      exact (congrArg₂ (· + ·) (i.from_apex hr (pieces_laws h) (pieces_nonempty h))
        (i.radial hr (pieces_laws h) (pieces_nonempty h))).trans (by ring)
  let A : ConeAction Y Z f L ρ := {
    V := V, metric := m, act := a, iso := isom, project := q, quotient := Q
    equiv := fun g x => (Orbit.move_proj epi g x).symm
    epi := epi
    fibers := fun u v e => by
      obtain ⟨k,hk⟩ := fiber e.symm
      exact ⟨k.val,k.property,hk⟩
    apex := S, invariant := preserve, apart := apart
    kernel := fun u t ht hw g hg ng => gap u t ht hw ⟨g,hg⟩ (fun e => ng (congrArg Subtype.val e))
    base := B, action := fun g x => congrArg Point.base (equiv g x), rim := rim, radial := radial
    short := fun x y => (mul_le_mul_of_nonneg_left (base_short hr h (φ x) (φ y)) hl.le).trans_eq
      (scale x y).symm
    comparison := fun x y s => (scale x y).trans_le
      (mul_le_mul_of_nonneg_left (base_comparison hr h s) hl.le) }
  exact ⟨Z,f,A,Equiv.refl V,ker,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,rfl,
    covering Q fiber pos (fun k : f.ker => preserve k.val) apart gap⟩

end Engel.Cone
