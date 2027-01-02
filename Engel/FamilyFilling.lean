module

public import Engel.LocalKernels
public import Engel.LocalConclusion

@[expose] public section

namespace Engel.Cone.Family
open Subgroup NC Stage Bounds
variable {Y : Stage} {u b : ℕ} {d : Scales} {r : Size}

/-- Conditions on a selected family, all expressed before forming
the quotient. The two membership requirements refer to full carrier
stabilizers and do not mention fixed points downstairs. -/
structure Ordinary (P : Family Y (invEps u) (10^35)) (d : Scales) (r : Size) : Prop where
  axes : P.Axes
  models : ∀ W, P.Presentation W r
  long : P.LongCosets
  short : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 → ∃ W, a ∈ P.E W
  pairs : ∀ a b, IsOfFinOrder a → IsOfFinOrder b →
    d.ell ≤ Y.energy a b → Y.energy a b ≤ 3*d.ell →
    ∃ W, Y.pairSpan d.m a b ≤ P.E W

variable {P : Family Y (invEps u) (10^35)}

theorem retained_pairs {D B : ℝ} {C : Set (Subgroup Y.G)} {hull : Subgroup Y.G → Set Y.X}
    (c : Y.Candidates D B C hull)
    (retain : ∀ E ∈ MaxPairs C, ∃ W, E ≤ P.E W)
    {a b : Y.G} {m : ℕ} (source : ∃ E ∈ C, Y.pairSpan m a b ≤ E) :
    ∃ W, Y.pairSpan m a b ≤ P.E W := by
  obtain ⟨E,he,sub⟩ := source
  obtain ⟨H,hh,le⟩ := c.maximal_above he
  obtain ⟨W,hw⟩ := retain H hh
  exact ⟨W,sub.trans (le.trans hw)⟩

noncomputable def Realization.regular (R : P.Realization) (o : P.Ordinary d r) :
    RegularStep Y R.Z u d r where
  geom := R.geom
  f := R.f
  cone := R.A
  base := R.mark
  chords := R.chords
  radii := R.radii
  axes := R.attached_axes o.axes
  models := R.stabilizers o.models
  lengths := R.length_floor o.long
  empty := R.empty_kernel
  kill a h t ht le := by
    obtain ⟨W,hw⟩ := o.short a h t ht le
    exact R.torsion W a hw
  selects a b ha hb lo hi := by
    obtain ⟨W,sub⟩ := o.pairs a b ha hb lo hi
    obtain ⟨v,hv⟩ := R.fixed W
    exact ⟨v,hv _ (sub (subset_closure (Set.mem_insert _ _))),
      hv _ (sub (subset_closure (Set.mem_insert_of_mem _ rfl)))⟩

theorem regular_step (geo : Geometry Y) (dev : P.Development (10^5))
    (lift : P.JointLifts (10^7)) (o : P.Ordinary d r) :
    ∃ Z, Nonempty (RegularStep Y Z u d r) := by
  obtain ⟨R⟩ := realize geo dev lift (by norm_num)
  exact ⟨R.Z,⟨R.regular o⟩⟩

/-- The initial quotient is built from the same metric construction.
Only the relations and stabilizers upstairs are supplied. -/
theorem first_step (geo : Geometry Y) (dev : P.Development (10^5))
    (lift : P.JointLifts (10^7)) (q : Words →* Y.G) (onto : Function.Surjective q)
    (nontrivial : Nontrivial Y.G)
    (short : ∀ j, Y.disp (q (FreeGroup.of j)) Y.base ≤ 2*10^31)
    (free : ∀ a : Y.G, IsOfFinOrder a → a = 1)
    (gap : ∀ a t, Y.Stable a t → 0 < t → 10^31 < t)
    (rel : ∀ j, ∃ W, q (initial j b) ∈ P.N W) (full : ∀ W, P.E W = P.N W) :
    Nonempty (Start u b) := by
  obtain ⟨R⟩ := realize geo dev lift (by norm_num)
  have seed : ∃ j, q (FreeGroup.of j) ≠ 1 := by
    by_contra! all
    have eq : q = 1 := by
      apply FreeGroup.ext_hom
      exact all
    obtain ⟨g,hg⟩ := exists_ne (1 : Y.G)
    obtain ⟨w,rfl⟩ := onto g
    exact hg (by rw [eq]; rfl)
  obtain ⟨j,hj⟩ := seed
  refine ⟨⟨Y,R.Z,geo,R.geom,q,onto,⟨_,hj,short j⟩,short,free,gap,R.f,R.A,R.mark,
    R.chords,?_,R.trivial_nodes full⟩⟩
  intro i
  obtain ⟨W,hw⟩ := rel i
  apply MonoidHom.mem_ker.mp
  rw [R.ker]
  exact P.local_le W hw

end Engel.Cone.Family

namespace Engel.Bounds
open Cone

def SelectedSystems : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p →
    ∀ T : PositiveStage F (blocks F) r, T.Y.Active scales →
      ∃ C : Family T.Y (invEps F) (10^35), C.Development (10^5) ∧ C.JointLifts (10^7) ∧
        C.Ordinary scales r

theorem active_from_systems (systems : SelectedSystems) : ActiveFillings := by
  intro r cls hp T active
  obtain ⟨C,dev,lift,o⟩ := systems r cls hp T active
  exact Family.regular_step T.geom dev lift o

end Engel.Bounds
