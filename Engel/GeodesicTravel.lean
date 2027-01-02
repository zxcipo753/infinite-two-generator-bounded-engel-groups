module

public import Engel.ChordLimit
public import Engel.ConeCompact

@[expose] public section

namespace Engel.Stage
open Filter Topology Cone
variable {Y : Stage} [ProperSpace Y.X]

/-- Pass from points at every distance level to a simultaneous
unit-speed parametrization of the entire segment. -/
theorem segment_travel (seg : Y.Segments) (x y : Y.X) (C : Set Y.X)
    (inside : ∀ w, dist x w + dist w y = dist x y → w ∈ C) :
    Travel C x y (dist x y) := by
  classical
  let d := dist x y
  let I := Set.Icc (0:ℝ) d
  have hd : 0 ≤ d := dist_nonneg
  let T := fun S : Finset ℝ => S.filter (· ∈ I)
  have data (S) := sample_chord seg (T S) 0 d x y (sub_zero d).symm
    (fun _ h => (Finset.mem_filter.mp h).2)
  choose z ends met using data
  let U := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have mem (t) (ht : t ∈ I) : ∀ᶠ S in (U : Filter (Finset ℝ)), t ∈ T S :=
    ((eventually_ge_atTop ({t} : Finset ℝ)).mono
      (fun _ h => Finset.mem_filter.mpr ⟨h (Finset.mem_singleton_self t),ht⟩)).filter_mono
      (Ultrafilter.of_le _)
  have lim (t : ℝ) : ∃ w, t ∈ I →
      Tendsto (fun S => z S t) (U : Filter (Finset ℝ)) (𝓝 w) := by
    by_cases ht : t ∈ I
    · obtain ⟨w,_,hw⟩ := (isCompact_closedBall x t).ultrafilter_le_nhds
        (U.map (fun S => z S t)) (by
          rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
          exact (mem t ht).mono fun S h => Metric.mem_closedBall.mpr (by
            rw [dist_comm,(ends S t h).1,sub_zero]))
      exact ⟨w,fun _ => hw⟩
    exact ⟨x,fun h => (ht h).elim⟩
  choose f hf using lim
  have edge (t) (ht : t ∈ I) : dist x (f t) = t ∧ dist (f t) y = d-t := by
    constructor
    · apply tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.dist (hf t ht)) tendsto_const_nhds
      exact (mem t ht).mono fun S h => ((ends S t h).1.trans (sub_zero t))
    apply tendsto_nhds_unique_of_eventuallyEq ((hf t ht).dist tendsto_const_nhds) tendsto_const_nhds
    exact (mem t ht).mono fun S h => (ends S t h).2
  refine ⟨hd,f,(dist_eq_zero.mp (edge 0 ⟨le_rfl,hd⟩).1).symm,
    dist_eq_zero.mp ((edge d ⟨hd,le_rfl⟩).2.trans (sub_self _)),?_,?_⟩
  · intro t ht h
    apply inside
    rw [(edge t ⟨ht,h⟩).1,(edge t ⟨ht,h⟩).2,add_sub_cancel]
  intro u v hu huv hv
  have p : u ∈ I := ⟨hu,huv.trans hv⟩
  have q : v ∈ I := ⟨hu.trans huv,hv⟩
  apply le_of_eq
  apply tendsto_nhds_unique_of_eventuallyEq ((hf u p).dist (hf v q)) tendsto_const_nhds
  filter_upwards [mem u p,mem v q] with S hs ht
  exact (met S _ hs _ ht).trans (by rw [abs_of_nonpos (sub_nonpos.mpr huv),neg_sub])

end Engel.Stage

namespace Engel.Cone
open Metric
variable {X : Type} [MetricSpace X] {D : ℝ} {C : Set X} {x y z w : X}

theorem slim_triangle (hyp : Hyperbolic X D) (onSide : dist x w + dist w y = dist x y)
    {S T : Set X} (a : Chord x z S) (b : Chord y z T) :
    ∃ p ∈ S ∪ T, dist w p ≤ 3*D := by
  have g : gp x y w = 0 := by unfold gp; rw [dist_comm w x,onSide]; ring
  have low := hyp x y z w
  rw [g] at low
  rcases min_le_iff.mp (sub_nonpos.mp low) with l|l
  · obtain ⟨p,hp,h⟩ := chord_point hyp a w
    exact ⟨p,Or.inl hp,by linarith⟩
  obtain ⟨p,hp,h⟩ := chord_point hyp b w
  exact ⟨p,Or.inr hp,by linarith⟩

theorem slim_quadrilateral (hyp : Hyperbolic X D) (hd : 0 ≤ D)
    (onSide : dist x w + dist w y = dist x y)
    {a b : X} {S T U : Set X} (l : Chord x a S) (m : Chord a b T) (r : Chord y b U) :
    ∃ p ∈ S ∪ T ∪ U, dist w p ≤ 4*D := by
  have g : gp x y w = 0 := by unfold gp; rw [dist_comm w x,onSide]; ring
  have low := hyp x y a w
  rw [g] at low
  rcases min_le_iff.mp (sub_nonpos.mp low) with e|e
  · obtain ⟨p,hp,h⟩ := chord_point hyp l w
    exact ⟨p,Or.inl (Or.inl hp),by linarith⟩
  have k := hyp y a b w
  rcases min_le_iff.mp (show min (gp y b w) (gp a b w) ≤ 2*D by linarith) with i|i
  · obtain ⟨p,hp,h⟩ := chord_point hyp r w
    exact ⟨p,Or.inr hp,by linarith⟩
  obtain ⟨p,hp,h⟩ := chord_point hyp m w
  exact ⟨p,Or.inl (Or.inr hp),by linarith⟩

end Engel.Cone
