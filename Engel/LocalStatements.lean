module

public import Engel.EngelGroups

@[expose] public section

namespace Engel
open Filter Subgroup NC Bounds
variable {Y : Stage}

/-- Both energy estimates at the specified scales, without a conjugacy condition. -/
theorem Stage.pair_energy (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    {g h : Y.G} {t : ℝ} (a : Y.Stable g t) (b : Y.Stable h t) :
    let k := t+10000*10^8
    (k < Y.energy g h → Y.energy g h-k ≤ sInf (Y.gaps g h k) ∧
      sInf (Y.gaps g h k) ≤ Y.energy g h-k+60*10^8) ∧
    (t ≤ 10^27/100 → 10^27 ≤ Y.energy g h →
      3/2*Y.energy g h ≤ Y.energy g (h*g*h⁻¹) ∧
      Y.energy g (h*g*h⁻¹) ≤ 3*Y.energy g h) := by
  have ht : 0 ≤ t := ge_of_tendsto (a Y.base)
    (Eventually.of_forall fun _ => div_nonneg dist_nonneg (Nat.cast_nonneg _))
  exact ⟨fun le => Stage.gap_estimate seg hyp (by norm_num) a b ht le_rfl le,
    fun lt le => Stage.energy_growth seg hyp (by norm_num) a b ht le_rfl (by linarith)⟩

theorem Stage.variable_bound (geo : Geometry Y) {p : ℕ} (hp : p.Prime) (big : P F < p)
    (hist : History (c F) p Y.G) (initial : Y.DisplacementBound (10^15) (A F))
    (d : ℝ) (hd : 0 ≤ d) :
    Y.DisplacementBound d ((A F:ℝ) + 100*((c F:ℝ)+12)*(d+10^15)) := by
  have := geo.proper
  have := geo.discrete
  have lower (r) : c r ≤ P r := by unfold P; exact Nat.le_add_left _ _
  have gt : 2 < p := lt_of_le_of_lt ((show 2 ≤ 12 by decide).trans
    ((large F radius.1).trans (lower F))) big
  exact Stage.geometric_displacement geo.cover geo.segments geo.hyperbolic (by norm_num)
    hist (hp.odd_of_ne_two gt.ne') (by norm_num) (Nat.cast_nonneg _) initial hd

namespace Cone.Family.Realization
variable {r : Size} {u : ℕ} {P : Family Y (invEps u) (10^35)} (Q : P.Realization)

/-- The marking assertions on any realization, before iterating the filling. -/
theorem marked_subgroups (geo : Geometry Y)
    (models : ∀ W, P.Presentation W r) (long : P.LongCosets)
    {b : ℕ} (lo : 10^15 ≤ b) (hi : b ≤ 10^29) :
    (∀ (v : Q.A.nodes) (K : Type) [Group K] [Finite K] (α : Cp r →* MulAut K)
      (m : Q.A.MatchAt v (axialMap r α)) (T : Set (AxialQ r α)),
      Old Q.f (m.j '' T) ↔ ∀ x ∈ T, x.right = 1) ∧
    (∀ (v : Q.A.nodes) (K : Type) [Group K] [Finite K] (α : Cp r →* MulAut K)
      (m : Q.A.MatchAt v (pairMap r α)) (T : Set (PairQ r α)),
      Old Q.f (m.j '' T) ↔ ∃ x, AxisGen r x ∧ ∀ a ∈ T, a.right ∈ zpowers x) ∧
    (∀ (H K : Subgroup Y.G), Finite H → Finite K → ∀ q : Q.Z.G,
      ∃ t : Y.G, ∀ x ∈ H, ∀ y ∈ K, q*Q.f x*q⁻¹ = Q.f y → t*x*t⁻¹ = y) ∧
    (∀ T : Set Y.G, Finite (closure T) → ∀ x : Q.A.V, Q.A.outside b (Q.A.project x) →
      (∀ a ∈ T, Q.Z.disp (Q.f a) (Q.A.project x) ≤ 5*b) →
      ∃ l : T → Y.G, (∀ a, Q.f (l a) = Q.f a.val ∧
        dist x (l a • x) = Q.Z.disp (Q.f a.val) (Q.A.project x)) ∧
        Finite (closure (Set.range l)) ∧ ∃ t : Y.G, ∀ a : T, t*a.val*t⁻¹ = l a) := by
  have := Q.geom.proper
  have := Q.geom.discrete
  have big := finite_scale u
  have one : 1 ≤ (invEps u:ℝ) := by linarith
  have modl := fun v => Q.A.model_of_compatible v (Q.A.from_stabilizer (Q.stabilizers models v))
  have floor := Q.length_floor long
  have port {v : Q.A.nodes} {E H : Type} [Group E] [Group H] {π : E →* H}
      (m : Q.A.MatchAt v π) (T : Set H) : Old Q.f (m.j '' T) ↔ Old π T :=
    Q.A.old_model (by linarith) (b := 10^15) (by decide) (by norm_num)
      (cutoff_gap _ (by decide)) modl floor geo.segments geo.hyperbolic
      (by rw [Nat.cast_pow,Nat.cast_ofNat]; linarith)
      Q.geom.segments Q.geom.hyperbolic (by norm_num) m T
  exact ⟨fun _ _ _ _ α m T => (port m T).trans (axial_designated r α T),
    fun _ _ _ _ α m T => (port m T).trans (pair_designated r α T),
    Q.A.lift_marks one lo hi modl floor geo.segments geo.hyperbolic Q.geom.segments Q.geom.hyperbolic,
    Q.A.lift_generators one lo hi modl floor geo.segments geo.hyperbolic Q.geom.segments Q.geom.hyperbolic⟩

theorem short_string (geo : Geometry Y)
    (models : ∀ W, P.Presentation W r) (long : P.LongCosets)
    (a h : Q.Z.G) (k : ℕ)
    (short : ∀ i ≤ k, ¬ Q.Z.elementary a (W a h i) ∧ Q.Z.energy a (W a h i) ≤ 10^27) :
    ∃ x y, Q.f x = a ∧ Q.f y = h ∧ (IsOfFinOrder x → IsConj a h → IsConj x y) ∧
      ∀ i ≤ k, Q.f (W x y i) = W a h i ∧ Y.energy x (W x y i) ≤ (U u:ℝ) := by
  have := Q.geom.proper
  have := Q.geom.discrete
  exact ConeAction.lift_at_scale u Q.A
    (fun v => Q.A.model_of_compatible v (Q.A.from_stabilizer (Q.stabilizers models v)))
    (Q.length_floor long) geo.segments geo.hyperbolic Q.geom.segments Q.geom.hyperbolic a h k short

end Cone.Family.Realization
end Engel
