module

public import Engel.SmallFillings

@[expose] public section

namespace Engel
open Bounds Subgroup NC

/-- The index zero here is the first positive stage, marked directly
from the free group. All subsequent arrows retain their cone spaces. -/
structure FillingTower (u b : ℕ) (r : Size) (d : Scales) where
  stage : ℕ → PositiveStage u b r
  first : ∀ g : (stage 0).Y.G, IsOfFinOrder g → g = 1
  arrow : ∀ i, RegularStep (stage i).Y (stage (i+1)).Y u d r
  marks : ∀ i, (arrow i).f.comp (stage i).mark = (stage (i+1)).mark

namespace FillingTower
variable {u b : ℕ} {r : Size} {d : Scales} (C : FillingTower u b r d)

theorem construct (S : Start u b) (cls : r.c = c u)
    (active : ∀ T : PositiveStage u b r, T.Y.Active d → ∃ Z, Nonempty (RegularStep T.Y Z u d r)) :
    ∃ C : FillingTower u b r d, C.stage 0 = S.firstStage cls := by
  choose successor h using fun T => PositiveStage.step_exists cls T (active T)
  let step := fun T => Classical.choice (h T)
  let T : ℕ → PositiveStage u b r :=
    Nat.rec (S.firstStage cls) (fun _ U => U.advance cls (step U))
  have := S.next.proper
  have := S.next.discrete
  have free := S.cone.initial_torsion S.free S.tips S.next.segments S.next.hyperbolic
    (b := 10^15) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨T,free,fun n => step (T n),fun _ => rfl⟩,rfl⟩

theorem compatible (i) (v) : (C.arrow i).cone.Compatible v r :=
  (C.arrow i).cone.from_stabilizer ((C.arrow i).models v)

theorem step (i) : Step r.c r.p (C.arrow i).f := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  exact (C.arrow i).cone.history_step (by linarith [finite_scale u]) (C.compatible i)
    (C.arrow i).lengths (C.stage i).retained.history (C.stage i).geom.segments
    (C.stage i).geom.hyperbolic (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic

theorem two_marks (i) (K H : Subgroup (C.stage i).Y.G) (k : Finite K) (h : Finite H)
    (q : (C.stage (i+1)).Y.G) :
    ∃ t : (C.stage i).Y.G, ∀ x ∈ K, ∀ y ∈ H,
      q*(C.arrow i).f x*q⁻¹ = (C.arrow i).f y → t*x*t⁻¹ = y := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  exact (C.arrow i).cone.lift_marks (by linarith [finite_scale u])
    (b := 10^15) le_rfl (by decide)
    (fun v => (C.arrow i).cone.model_of_compatible v (C.compatible i v)) (C.arrow i).lengths
    (C.stage i).geom.segments (C.stage i).geom.hyperbolic
    (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic K H k h q

theorem unique_node (i) (S : Subgroup (C.stage (i+1)).Y.G) (fin : Finite S)
    (fresh : ¬ Old (C.arrow i).f S) :
    ∃! v : (C.arrow i).cone.nodes, ∀ g ∈ S, g • v.val = v.val := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  have e : closure (S : Set (C.stage (i+1)).Y.G) = S := Subgroup.closure_eq S
  obtain ⟨v,fix,unique,_⟩ := (C.arrow i).cone.fresh_center (finite_scale u) (C.arrow i).chords
    (C.arrow i).axes (C.stage i).geom.segments (C.stage i).geom.hyperbolic
    (C.stage i).retained.width (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic
    (fun w => (C.arrow i).cone.model_of_compatible w (C.compatible i w)) (C.arrow i).lengths
    (S := (S : Set (C.stage (i+1)).Y.G)) (by rwa [e]) (by rwa [e])
  rw [e] at fix unique
  exact ⟨v,fix,unique⟩

theorem new_transport (i) (S : Subgroup (C.stage (i+1)).Y.G) (fin : Finite S)
    (fresh : ¬ Old (C.arrow i).f S) (v : (C.arrow i).cone.nodes)
    (at_v : ∀ g ∈ S, g • v.val = v.val) (q : (C.stage (i+1)).Y.G)
    (into : ∀ g ∈ S, (q*g*q⁻¹) • v.val = v.val) : q • v.val = v.val := by
  let w : (C.arrow i).cone.nodes := ⟨q⁻¹ • v.val,(C.arrow i).cone.preserved _ _ v.property⟩
  have fix (g) (hg : g ∈ S) : g • w.val = w.val := by
    change g • q⁻¹ • v.val = q⁻¹ • v.val
    rw [← inv_smul_smul q (g • q⁻¹ • v.val),← mul_smul,← mul_smul]
    simp only [mul_smul] at *
    rw [into g hg]
  have e := congrArg Subtype.val ((C.unique_node i S fin fresh).unique at_v fix)
  exact (inv_smul_eq_iff.mp (show q⁻¹ • v.val = v.val from e.symm)).symm

theorem local_ports (i) {v : (C.arrow i).cone.nodes} {E Q : Type} [Group E] [Group Q]
    {π : E →* Q} (m : (C.arrow i).cone.MatchAt v π) (T : Set Q) :
    Old (C.arrow i).f (m.j '' T) ↔ Old π T := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  have big := finite_scale u
  exact (C.arrow i).cone.old_model (by linarith) (b := 10^15) (by decide) (by norm_num)
    (cutoff_gap _ (by decide))
    (fun w => (C.arrow i).cone.model_of_compatible w (C.compatible i w)) (C.arrow i).lengths
    (C.stage i).geom.segments (C.stage i).geom.hyperbolic (by rw [Nat.cast_pow,Nat.cast_ofNat]; linarith)
    (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic (by norm_num) m T

end FillingTower

theorem Bounds.filling_tower (up : Cone.SmallUpstairs) (cmp : ActiveComparisons)
    (S : Start F (blocks F)) (r : Size) (cls : r.c = c F) (large : P F < r.p) :
    ∃ C : FillingTower F (blocks F) r scales, C.stage 0 = S.firstStage cls :=
  FillingTower.construct S cls (active_of_comparisons up cmp r cls large)

end Engel
