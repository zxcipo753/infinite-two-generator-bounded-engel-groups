module

public import Engel.GlobalConeBound

@[expose] public section

namespace Engel.Cone.Family
open Metric Real
variable {Y : Stage} {L R : ℝ} (P : Family Y L R)

open Subgroup QuotientGroup

theorem cone_theorem (geo : Geometry Y) (eqv : P.Equivariant) (h : P.Small)
    (large : 10^35 ≤ R) :
    ∃ Q : P.Realization, Hyperbolic Q.Z.X 15100000 ∧
      ∀ p : P.V, ∀ t, (∀ W, t ≤ glued p (.apex W)) →
        ∀ g ∈ P.J, g ≠ 1 → min (2*t) (R/5) ≤ glued p (rotate P.strong P.inv g p) := by
  have r := P.cone_quotient geo eqv (D := 10^5) (by norm_num) (by linarith)
    (by norm_num) (P.upstairs_bound h)
  rwa [show (151:ℝ)*10^5 = 15100000 by norm_num] at r

namespace Realization
variable {P} (Q : P.Realization)

def image (x : P.X) := Q.A.project (Q.ι (.base x))

theorem short_map (x y : P.X) : dist (Q.image x) (Q.image y) ≤ dist x y := by
  apply (quotient_short Q.A.quotient _ _).trans
  rw [Q.metric]
  exact base_short P.radius P.strong x y

theorem map_action (g : Y.G) (x : P.X) : Q.image (g • x) = Q.f g • Q.image x := by
  unfold image
  rw [← Q.A.equiv,← Q.action]
  rfl

theorem closed_ball (p : Q.A.V) (r t : ℝ) (hr : r ≤ R/20) (ht : 2*r ≤ t)
    (h : ∀ w ∈ Q.A.apex, t ≤ dist p w) :
    Set.BijOn Q.A.project (closedBall p r) (closedBall (Q.A.project p) r) ∧
      ∀ x ∈ closedBall p r, ∀ y ∈ closedBall p r,
        dist (Q.A.project x) (Q.A.project y) = dist x y := by
  refine ball_image Q.A.quotient hr ht (fun j ne => ?_)
  by_cases l : 0 ≤ t
  · exact Q.A.kernel p t l h j.val j.property (fun eq => ne (Subtype.ext eq))
  exact (min_le_left _ _).trans ((by linarith : 2*t ≤ 0).trans dist_nonneg)

def node (i : P.Index) := Q.A.project (Q.ι (.apex i))

theorem node_image (i : P.Index) :
    (P.E i).map Q.f = MulAction.stabilizer Q.Z.G (Q.node i) := by
  have fix (u : Y.G) : u ∈ P.E i ↔ u • Q.ι (.apex i) = Q.ι (.apex i) := by
    rw [← Q.action,Q.ι.injective.eq_iff]
    rfl
  ext g
  constructor
  · rintro ⟨u,h,rfl⟩
    change Q.f u • Q.A.project (Q.ι (.apex i)) = _
    rw [← Q.A.equiv,(fix u).mp h]
    rfl
  intro h
  obtain ⟨u,rfl⟩ := Q.A.epi g
  obtain ⟨k,hk,e⟩ := Q.A.fibers (u • Q.ι (.apex i)) (Q.ι (.apex i))
    (by rw [Q.A.equiv]; exact h)
  exact ⟨k*u,(fix _).mpr (by rw [mul_smul,e]),by rw [map_mul,hk,one_mul]⟩

theorem local_quotient (i : P.Index) :
    ∃ (_normal : ((P.N i).subgroupOf (P.E i)).Normal),
      ∃ e : (P.E i ⧸ (P.N i).subgroupOf (P.E i)) ≃* MulAction.stabilizer Q.Z.G (Q.node i),
        ∀ x : P.E i, (e (QuotientGroup.mk x)).val = Q.f x.val := by
  let q := Q.f.subgroupMap (P.E i)
  have eq : (P.N i).subgroupOf (P.E i) = q.ker := by
    ext x
    change x.val ∈ P.N i ↔ q x = 1
    rw [← Q.inter i,mem_inf,and_iff_right x.property]
    exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have nor : ((P.N i).subgroupOf (P.E i)).Normal := by rw [eq]; infer_instance
  let e := quotientKerEquivOfSurjective q (Q.f.subgroupMap_surjective _)
  exact ⟨nor,((quotientMulEquivOfEq eq).trans e).trans (MulEquiv.subgroupCongr
    (Q.node_image i)),fun _ => rfl⟩

end Realization
end Engel.Cone.Family
