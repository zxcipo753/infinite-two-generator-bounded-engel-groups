module

public import Engel.FamilyRotors
public import Engel.FamilyFilling
public import Engel.ConeFourPoint

@[expose] public section

namespace Engel.Cone.Family
open Stage Bounds
variable {Y : Stage} {u b : ℕ} {P : Family Y (invEps u) (10^35)}

theorem full_equivariant (full : ∀ W, P.E W = P.N W) : P.Equivariant := by
  intro W g k m
  rw [← full]
  have act (a b : P.upstairs.G) (x : P.upstairs.X) (f : b • x = x) :
      a*b*a⁻¹ ∈ MulAction.stabilizer P.upstairs.G (a • x) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, f]
  have h := act g k (P.tip W) (P.kernel_le W m)
  unfold E
  rw [← P.tip_move g W]
  exact h

theorem rotating_realization (geo : Geometry Y) (eqv : P.Equivariant)
    (hyp : Hyperbolic P.upstairs.X (10^5)) (lift : P.JointLifts (10^7)) :
    Nonempty P.Realization :=
  realize geo (P.development eqv (by norm_num) (by norm_num) hyp) lift (by norm_num)

theorem geometric_start (geo : Geometry Y) (hyp : Hyperbolic P.upstairs.X (10^5))
    (lift : P.JointLifts (10^7)) (q : Words →* Y.G) (onto : Function.Surjective q)
    (nontrivial : Nontrivial Y.G)
    (short : ∀ j, Y.disp (q (FreeGroup.of j)) Y.base ≤ 2*10^31)
    (free : ∀ a : Y.G, IsOfFinOrder a → a = 1)
    (gap : ∀ a t, Y.Stable a t → 0 < t → 10^31 < t)
    (rel : ∀ j, ∃ W, q (initial j b) ∈ P.N W) (full : ∀ W, P.E W = P.N W) :
    Nonempty (Start u b) :=
  first_step geo (P.development (full_equivariant full) (by norm_num) (by norm_num) hyp)
    lift q onto nontrivial short free gap rel full

end Engel.Cone.Family

namespace Engel.Bounds
open Cone

def GeometricSystems : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p →
    ∀ T : PositiveStage F (blocks F) r, T.Y.Active scales →
      ∃ C : Family T.Y (invEps F) (10^35), C.Equivariant ∧
        Hyperbolic C.upstairs.X (10^5) ∧ C.JointLifts (10^7) ∧ C.Ordinary scales r

theorem active_geometric (systems : GeometricSystems) : ActiveFillings := by
  apply active_from_systems
  intro r cls hp T active
  obtain ⟨C,eqv,hyp,lift,o⟩ := systems r cls hp T active
  exact ⟨C,C.development eqv (by norm_num) (by norm_num) hyp,lift,o⟩

end Engel.Bounds
