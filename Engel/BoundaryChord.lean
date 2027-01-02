module

public import Engel.IntrinsicCompact
public import Engel.AxisExistence

@[expose] public section

namespace Engel.Stage
open Cone Filter Topology
variable {Y : Stage} {D C : ℝ} {x : Y.X} {U V : ℝ → Set Y.X}

/-- The endpoints may escape at unrelated rates. Center each chord
at the coordinate of the comparison tripod's branch point. -/
theorem boundary_samples (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (aU : Antitone U) (aV : Antitone V)
    (far : ∀ R, ∃ u ∈ U R, ∃ v ∈ V R, R+C ≤ dist x u ∧ R+C ≤ dist x v ∧ gp u v x ≤ C)
    (S : Finset ℝ) :
    ∃ z : ℝ → Y.X, (∀ t ∈ S, dist (z t) x ≤ |t| + C + 2*D) ∧
      (∀ s ∈ S, ∀ t ∈ S, dist (z s) (z t) = |s-t|) ∧
      (∀ s ≥ 0, -s ∈ S → ∃ u ∈ U s, s ≤ gp (z (-s)) u (z 0)) ∧
      (∀ s ≥ 0, s ∈ S → ∃ v ∈ V s, s ≤ gp (z s) v (z 0)) := by
  classical
  let T := insert 0 S
  have h0 : (0:ℝ) ∈ T := Finset.mem_insert_self _ _
  have sub : S ⊆ T := Finset.subset_insert _ _
  obtain ⟨w,_,hw⟩ := T.exists_max_image (fun t => |t|) ⟨0,h0⟩
  obtain ⟨u,hu,v,hv,du,dv,small⟩ := far |w|
  let a := dist x u - gp u v x
  let b := dist x v - gp u v x
  have len : dist u v = b - (-a) := by unfold a b gp; ring
  obtain ⟨z,ends,met⟩ := sample_chord seg T (-a) b u v len (by
    intro t ht
    have := abs_le.mp (hw t ht)
    unfold a b
    constructor <;> linarith)
  have mid : dist (z 0) x ≤ C+2*D := by
    have k := hyp u v x (z 0)
    obtain ⟨l,h⟩ := ends 0 h0
    rw [dist_comm u (z 0)] at l
    rcases le_total (gp u x (z 0)) (gp v x (z 0)) with he|he
    · rw [min_eq_left he] at k
      unfold a b gp at *
      linarith [dist_comm u x]
    rw [min_eq_right he] at k
    unfold a b gp at *
    linarith [dist_comm v x]
  refine ⟨z,?_,fun s hs t ht => met s (sub hs) t (sub ht),?_,?_⟩
  · intro t ht
    apply (dist_triangle _ (z 0) _).trans
    rw [met _ (sub ht) _ h0,sub_zero]
    linarith
  · intro s hs ht
    have r := hw _ (sub ht)
    rw [abs_neg,abs_of_nonneg hs] at r
    refine ⟨u,aU r hu,?_⟩
    unfold gp
    rw [met _ h0 _ (sub ht),zero_sub,neg_neg,abs_of_nonneg hs,dist_comm (z 0) u,
      dist_comm (z (-s)) u,(ends 0 h0).1,(ends _ (sub ht)).1]
    linarith
  intro s hs ht
  refine ⟨v,aV ((le_abs_self s).trans (hw _ (sub ht))) hv,?_⟩
  unfold gp
  rw [met _ h0 _ (sub ht),zero_sub,abs_neg,abs_of_nonneg hs,(ends 0 h0).2,(ends _ (sub ht)).2]
  linarith

def Approaches (Y : Stage) (γ : ℝ → Y.X) (e : ℝ) (S : ℝ → Set Y.X) : Prop :=
  ∀ B : ℝ, ∃ s ≥ (0:ℝ), ∃ p ∈ S B, B ≤ gp (γ (e*s)) p (γ 0)

theorem boundary_chord [ProperSpace Y.X] (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (aU : Antitone U) (aV : Antitone V)
    (far : ∀ R, ∃ u ∈ U R, ∃ v ∈ V R, R+C ≤ dist x u ∧ R+C ≤ dist x v ∧ gp u v x ≤ C) :
    ∃ γ, Line γ ∧ dist (γ 0) x ≤ C+2*D ∧
      Y.Approaches γ (-1) U ∧ Y.Approaches γ 1 V := by
  classical
  choose z bound met neg pos using boundary_samples seg hyp aU aV far
  obtain ⟨γ,l,lim⟩ := finite_limit (x := x) z (fun t => ⟨_,fun S => bound S t⟩) met
  let f := (Ultrafilter.of (atTop : Filter (Finset ℝ)) : Filter (Finset ℝ))
  have mem (t) : ∀ᶠ S in f, t ∈ S :=
    ((eventually_ge_atTop ({t} : Finset ℝ)).mono
      (fun _ h => h (Finset.mem_singleton_self t))).filter_mono (Ultrafilter.of_le _)
  have meet (e : ℝ) (S : ℝ → Set Y.X) (anti : Antitone S)
      (h : ∀ T, ∀ s ≥ 0, e*s ∈ T → ∃ p ∈ S s, s ≤ gp (z T (e*s)) p (z T 0)) :
      Y.Approaches γ e S := by
    intro B
    let s := max B 0 + 2
    have big : B+2 ≤ s := by unfold s; linarith [le_max_left B 0]
    have hs : 0 ≤ s := by unfold s; linarith [le_max_right B 0]
    obtain ⟨T,ht,a,b⟩ := ((mem (e*s)).and ((Metric.tendsto_nhds.mp (lim 0) 1
      (by norm_num)).and (Metric.tendsto_nhds.mp (lim (e*s)) 1 (by norm_num)))).exists
    obtain ⟨p,hp,high⟩ := h T s hs ht
    refine ⟨s,hs,p,anti (by linarith : B ≤ s) hp,?_⟩
    have k := shift_product (z T 0) (γ 0) p (z T (e*s)) (γ (e*s))
    rw [gp_comm p,gp_comm p] at k
    linarith
  refine ⟨γ,l,?_,meet (-1) U aU (by simpa only [neg_one_mul] using neg),
    meet 1 V aV (by simpa only [one_mul] using pos)⟩
  apply le_of_tendsto ((lim 0).dist tendsto_const_nhds)
  exact (mem 0).mono fun S h => by simpa using bound S 0 h

end Engel.Stage
