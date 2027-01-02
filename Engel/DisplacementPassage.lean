module

public import Engel.SmallLifts
public import Engel.GeometricDisplacement

@[expose] public section

namespace Engel.ConeAction
open Subgroup
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ D : ℝ} (A : ConeAction Y Z f L ρ)

/-- A single endpoint lift works for every member of an arbitrary set.
At each subdivision point the displacement comparison starts afresh. -/
theorem along_set {b : ℝ} (hb : 0 < b) (big : 1000*b ≤ ρ)
    (seg : Z.Segments) (T : Set Y.G) (v : A.V) (y : Z.X)
    (start : ∀ g ∈ T, dist v (g • v) ≤ 10*b)
    (good : ∀ z, dist (A.project v) z + dist z y = dist (A.project v) y →
      A.outside b z ∧ ∀ g ∈ T, Z.disp (f g) z ≤ 10*b) :
    ∃ w, A.project w = y ∧ ∀ g ∈ T, dist w (g • w) ≤ 10*b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (dist (A.project v) y / b)
  suffices aux : ∀ m : ℕ, ∀ u : A.V,
      dist (A.project v) (A.project u) + dist (A.project u) y = dist (A.project v) y →
      dist (A.project u) y ≤ m*b → (∀ g ∈ T, dist u (g • u) ≤ 10*b) →
      ∃ w, A.project w = y ∧ ∀ g ∈ T, dist w (g • w) ≤ 10*b from
    aux n v (by simp) ((div_lt_iff₀ hb).mp hn).le start
  intro m
  induction m with
  | zero =>
    intro u _ hd hu
    rw [Nat.cast_zero,zero_mul] at hd
    exact ⟨u,dist_eq_zero.mp (le_antisymm hd dist_nonneg),hu⟩
  | succ m ih =>
    intro u he hd hu
    rw [Nat.cast_succ] at hd
    let r := min b (dist (A.project u) y)
    obtain ⟨x,_,hx,hx'⟩ := seg (A.project u) y r (le_min hb.le dist_nonneg) (min_le_right _ _)
    have hr : r ≤ b := min_le_left _ _
    have path : dist (A.project v) x + dist x y = dist (A.project v) y := by
      linarith [dist_triangle (A.project v) x y,dist_triangle (A.project v) (A.project u) x]
    obtain ⟨w,hw,dw⟩ := A.neighborhood hb.le big (good _ he).1 (y := x) (by linarith)
    apply ih w (by rwa [hw])
    · rw [hw,hx']
      unfold r
      rcases le_total b (dist (A.project u) y) with h|h
      · rw [min_eq_left h]; linarith
      rw [min_eq_right h,sub_self]
      positivity
    intro g hg
    obtain ⟨ext,sm⟩ := good x path
    rw [← hw] at ext sm
    obtain ⟨l,_,e,uniq⟩ := A.preferred hb big ext _ (sm g hg)
    have eq := uniq g rfl (by
      linarith [hu g hg,dist_triangle w u (g • w),dist_triangle u (g • u) (g • w),dist_comm u w,A.iso g u w])
    rw [← eq]
    exact e.trans_le (sm g hg)

theorem radial_choice (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    (v : A.V) (ext : A.outside b (A.project v)) :
    ∃ u : Y.X, dist v (A.base u) ≤ 100*b ∧
      ∀ g : Y.G, dist v (g • v) ≤ 10*b → Y.disp g u ≤ L*Bounds.cutoff b := by
  have near : ∃ u, dist v (A.base u) ≤ 100*b := by
    rcases A.radial v with ⟨x,e⟩|⟨w,hw,x,t⟩
    · exact ⟨x,by rw [e,dist_self]; positivity⟩
    exact ⟨x,by linarith [A.outside_up ext w hw]⟩
  obtain ⟨u,hu⟩ := near
  refine ⟨u,hu,fun g h => ?_⟩
  have d : dist (A.base u) (A.base (g • u)) ≤ 210*b := by
    rw [A.action]
    linarith [dist_triangle (A.base u) v (g • A.base u),
      dist_triangle v (g • v) (g • A.base u),A.iso g v (A.base u),dist_comm v (A.base u)]
  have pos : 0 < (b:ℝ) := by positivity
  apply (A.comparison _ _ (by linarith : dist (A.base u) (A.base (g • u)) < 2*ρ)).trans
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (Real.sinh_le_sinh.mpr (by linarith : dist (A.base u) (A.base (g • u))/2 ≤ 105*b))
    Real.pi_pos.le).trans (Bounds.radial_cap b hb)) hl.le

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

include A in
theorem displacement_passage (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (hd : D ≤ b)
    {B : ℝ} (bound : Y.DisplacementBound (L*Bounds.cutoff b) B) :
    Z.DisplacementBound b (200*b+B/L) := by
  intro S ne x y h
  have pos : 0 < (b:ℝ) := by positivity
  have move (z : Z.X) (hz : dist x z + dist z y = dist x y) (g : Z.G) (hg : g ∈ S) :
      Z.disp g z ≤ 10*b := (Stage.segment_move hyp g x y z hz (h g hg).1
        (h g hg).2).trans (by linarith)
  have ext (z : Z.X) (hz : dist x z + dist z y = dist x y) : A.outside b z := by
    by_contra bad
    obtain ⟨F,fin,sub⟩ := A.inside pos bad
    have inc : closure S ≤ F := (closure_le _).mpr (fun g hg => sub g (move z hz g hg))
    exact ne (Group.IsVirtuallyCyclic.of_injective _ (inclusion_injective inc))
  obtain ⟨v,rfl⟩ := A.quotient.onto x
  have ev := ext (A.project v) (by simp)
  let T := {g : Y.G | f g ∈ S ∧ dist v (g • v) ≤ 10*b}
  have image : f '' T = S := by
    ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu.1
    intro hg
    have small := move (A.project v) (by simp) _ hg
    obtain ⟨u,e,d,_⟩ := A.preferred pos big ev g small
    exact ⟨u,⟨e.symm ▸ hg,d.trans_le small⟩,e⟩
  have n : ¬ Group.IsVirtuallyCyclic (closure T) := by
    intro vc
    have im : Group.IsVirtuallyCyclic ((closure T).map f) :=
      Group.IsVirtuallyCyclic.of_surjective _ (f.subgroupMap_surjective _)
    rw [MonoidHom.map_closure,image] at im
    exact ne im
  obtain ⟨w,hw,dw⟩ := A.along_set pos big seg T v y (fun _ hg => hg.2)
    (fun z hz => ⟨ext z hz,fun _ hg => move z hz _ hg.1⟩)
  obtain ⟨u,du,mu⟩ := A.radial_choice hl hb big v ev
  obtain ⟨t,dt,mt⟩ := A.radial_choice hl hb big w (by rw [hw]; exact ext _ (by simp))
  have d := bound T n u t (fun g hg => ⟨mu g hg.2,mt g (dw _ hg)⟩)
  have len : dist (A.base u) (A.base t) ≤ B/L := by
    rw [le_div_iff₀ hl,mul_comm]
    exact (A.short u t).trans d
  rw [← hw]
  apply (Cone.quotient_short A.quotient v w).trans
  linarith [dist_triangle v (A.base u) w,dist_triangle (A.base u) (A.base t) w,
    dist_comm w (A.base t)]

end Engel.ConeAction
