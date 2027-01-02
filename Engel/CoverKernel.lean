module

public import Engel.IndependentPowers
public import Engel.Consequences
public import Engel.FillingTower
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section

namespace Engel
open Subgroup
variable {M H : Type} [Group M] [Group H] {k u b : ℕ} {r : NC.Size} {Y : Stage}

/-- A word witnessing failure of the law in a free subgroup gives
an infinite-order element in the image of the cover kernel. -/
theorem kernel_infinite_order (q : M →* H) (law : Law k H)
    (φ : M →* Y.G) (onto : Function.Surjective φ) (j : Words →* Y.G)
    (inj : Function.Injective j) :
    ∃ g ∈ q.ker.map φ, ¬ IsOfFinOrder g := by
  have bad := not_free_law k
  unfold Law at bad
  push Not at bad
  obtain ⟨x,y,ne⟩ := bad
  obtain ⟨a,ha⟩ := onto (j x)
  obtain ⟨b,hb⟩ := onto (j y)
  refine ⟨j (e x y k),⟨e a b k,MonoidHom.mem_ker.mpr (by rw [map_e,law]),
    by rw [map_e,ha,hb,map_e]⟩,?_⟩
  intro fin
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  apply ne
  apply pow_left_injective hn.ne'
  change e x y k ^ n = (1 : Words)^n
  apply inj
  rw [map_pow,h,one_pow,map_one]

namespace Geometry
variable (geo : Geometry Y) (ne : ¬ Group.IsVirtuallyCyclic Y.G)
include geo ne

theorem free : ∃ j : Words →* Y.G, Function.Injective j := by
  have := geo.proper
  have := geo.discrete
  exact Stage.free_subgroup geo.cover geo.segments geo.hyperbolic (by norm_num) ne

theorem normal_non_elementary (N : Subgroup Y.G) [norm : N.Normal]
    {g : Y.G} (mem : g ∈ N) (inf : ¬ IsOfFinOrder g) :
    ¬ Group.IsVirtuallyCyclic N := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨h,out⟩ := Stage.outside_power_group geo.cover geo.segments geo.hyperbolic
    (by norm_num) ne inf
  intro vc
  exact out (powerGroup_rigidity inf
    (Stage.powerGroup_cyclic geo.cover geo.segments geo.hyperbolic (by norm_num) inf)
    h (powerGroup_maximal vc inf mem (by simpa only [inv_inv] using norm.conj_mem g mem h⁻¹)))

theorem normal_free (N : Subgroup Y.G) [norm : N.Normal]
    {g : Y.G} (mem : g ∈ N) (inf : ¬ IsOfFinOrder g) :
    ∃ j : Words →* Y.G, Function.Injective j ∧ j.range ≤ N := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨h,_,n,ok⟩ := Stage.free_conjugates geo.cover geo.segments geo.hyperbolic
    (by norm_num) ne inf
  let j : Words →* Y.G := FreeGroup.lift (fun i : Bool => if i then (h*g*h⁻¹)^n else g^n)
  refine ⟨j,ok n le_rfl n le_rfl,?_⟩
  rw [← Subgroup.map_top,← FreeGroup.closure_range_of,MonoidHom.map_closure,closure_le]
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  unfold j
  rw [FreeGroup.lift_apply_of]
  cases i
  · exact N.pow_mem mem n
  exact N.pow_mem (norm.conj_mem g mem h) n

theorem cover_kernel (q : M →* H) (law : Law k H)
    (φ : M →* Y.G) (onto : Function.Surjective φ) :
    ¬ Group.IsVirtuallyCyclic (q.ker.map φ) ∧
      ∃ j : Words →* Y.G, Function.Injective j ∧ j.range ≤ q.ker.map φ := by
  obtain ⟨j,inj⟩ := geo.free ne
  obtain ⟨g,mem,inf⟩ := kernel_infinite_order q law φ onto j inj
  have : (q.ker.map φ).Normal := Subgroup.Normal.map inferInstance φ onto
  exact ⟨geo.normal_non_elementary ne _ mem inf,geo.normal_free ne _ mem inf⟩

/-- Only the normal-subgroup extension theorem is used here as input.
It is needed for non-elementary subgroups of this stage. -/
theorem countable_kernel (q : M →* H) (law : Law k H)
    (φ : M →* Y.G) (onto : Function.Surjective φ)
    (extend : ∀ N : Subgroup Y.G, ¬ Group.IsVirtuallyCyclic N →
      ∃ j : FreeGroup ℕ →* Y.G, Function.Injective j ∧ j.range ≤ N ∧
        ∀ U : Subgroup (FreeGroup ℕ), U.Normal → ∃ P : Subgroup Y.G, P.Normal ∧ P.comap j = U)
    (C : Type) [Group C] [Countable C] :
    ∃ L : Subgroup M, ∃ _ : L.Normal, L ≤ q.ker ∧
      ∃ v : C →* q.ker ⧸ (L.subgroupOf q.ker), Function.Injective v := by
  obtain ⟨j,_,inside,ext⟩ := extend _ (geo.cover_kernel ne q law φ onto).1
  exact kernel_quotient _ φ j inside ext C

end Geometry

theorem PositiveStage.free (S : PositiveStage u b r) :
    ∃ j : Words →* S.Y.G, Function.Injective j :=
  S.geom.free S.non_elementary

theorem FillingTower.free {d : Scales} (T : FillingTower u b r d) (i : ℕ) :
    ∃ j : Words →* (T.stage i).Y.G, Function.Injective j :=
  (T.stage i).free

theorem PositiveStage.free_cover (S : PositiveStage u b r) (φ : M →* S.Y.G)
    (onto : Function.Surjective φ) :
    ∃ j : Words →* M, Function.Injective j := by
  obtain ⟨j,inj⟩ := S.free
  exact free_upstairs φ onto j inj

end Engel
