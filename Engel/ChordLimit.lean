module

public import Engel.AxisTranslation

@[expose] public section

namespace Engel.Stage
open Cone Filter Topology
variable {Y : Stage} {D C : ℝ} {x : Y.X}

/-- Interpolation of a finite set of parameters uses only the distance
levels in Segments. Every pair of chosen points has the exact distance. -/
theorem sample_chord (seg : Y.Segments) (S : Finset ℝ) (a b : ℝ)
    (u v : Y.X) (len : dist u v = b-a) (bounds : ∀ t ∈ S, a ≤ t ∧ t ≤ b) :
    ∃ z : ℝ → Y.X, (∀ t ∈ S, dist u (z t) = t-a ∧ dist (z t) v = b-t) ∧
      ∀ s ∈ S, ∀ t ∈ S, dist (z s) (z t) = |s-t| := by
  classical
  induction S using Finset.induction_on_min generalizing a u with
  | empty => exact ⟨fun _ => u,by simp⟩
  | insert r S h ih =>
    obtain ⟨ha,hb⟩ := bounds r (Finset.mem_insert_self _ _)
    obtain ⟨w,_,hu,hv⟩ := seg u v (r-a) (by linarith) (by linarith)
    obtain ⟨z,ends,metric⟩ := ih r w (by linarith) (fun t ht =>
      ⟨(h _ ht).le,(bounds t (Finset.mem_insert_of_mem ht)).2⟩)
    let f := fun t => if t = r then w else z t
    have fr : f r = w := ite_eq_left rfl
    have fs (t : ℝ) (ht : t ∈ S) : f t = z t := ite_eq_right (h _ ht).ne'
    refine ⟨f,?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · rw [fr]; exact ⟨hu,by linarith⟩
      rw [fs t ht]
      exact ⟨by linarith [dist_triangle u w (z t),dist_triangle u (z t) v,ends t ht],(ends t ht).2⟩
    intro s hs0 t ht0
    rcases Finset.mem_insert.mp hs0 with rfl|hs <;> rcases Finset.mem_insert.mp ht0 with rfl|ht
    · simp
    · rw [fr,fs _ ht,abs_of_nonpos (sub_nonpos.mpr (h _ ht).le)]
      linarith [(ends _ ht).1]
    · rw [fr,fs _ hs,abs_of_nonneg (sub_nonneg.mpr (h _ hs).le),dist_comm]
      exact (ends _ hs).1
    rw [fs _ hs,fs _ ht]
    exact metric s hs t ht

theorem finite_limit [ProperSpace Y.X] (z : Finset ℝ → ℝ → Y.X)
    (bound : ∀ t, ∃ R : ℝ, ∀ S, t ∈ S → dist (z S t) x ≤ R)
    (metric : ∀ S, ∀ s ∈ S, ∀ t ∈ S, dist (z S s) (z S t) = |s-t|) :
    ∃ γ, Line γ ∧ ∀ t, Tendsto (fun S => z S t)
      (Ultrafilter.of (atTop : Filter (Finset ℝ)) : Filter (Finset ℝ)) (𝓝 (γ t)) := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have mem (t : ℝ) : ∀ᶠ S in (U : Filter (Finset ℝ)), t ∈ S :=
    ((eventually_ge_atTop ({t} : Finset ℝ)).mono
      (fun _ h => h (Finset.mem_singleton_self t))).filter_mono (Ultrafilter.of_le _)
  have lim (t : ℝ) : ∃ y, Tendsto (fun S => z S t) (U : Filter (Finset ℝ)) (𝓝 y) := by
    obtain ⟨R,h⟩ := bound t
    obtain ⟨y,_,hy⟩ := (isCompact_closedBall x R).ultrafilter_le_nhds
      (U.map (fun S => z S t)) (by
        rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        exact (mem t).mono fun S hs => Metric.mem_closedBall.mpr (h S hs))
    exact ⟨y,hy⟩
  choose γ hγ using lim
  refine ⟨γ,fun s t => ?_,hγ⟩
  apply tendsto_nhds_unique_of_eventuallyEq ((hγ s).dist (hγ t)) tendsto_const_nhds
  filter_upwards [mem s,mem t] with S hs ht
  exact metric S s hs t ht

/-- A point at coordinate s on a long symmetric chord has a large
Gromov product with the corresponding endpoint. -/
theorem chord_direction (hyp : Hyperbolic Y.X D) (hc : 0 ≤ C)
    {s R : ℝ} (far : s ≤ R) (z u v : Y.X)
    (len : dist x u = R) (small : dist z u ≤ R-s)
    (align : min R (dist x v) - C ≤ gp u v x) :
    min s (dist x v) - C - D ≤ gp z v x := by
  have p : s ≤ gp z u x := by
    unfold gp
    linarith [dist_triangle x z u]
  apply gp_link hyp
  · linarith [min_le_left s (dist x v)]
  rw [gp_comm]
  exact (sub_le_sub_right (min_le_min_right _ far) C).trans align

theorem limit_direction {d : ℕ → ℝ} {P : ℕ → Y.X} {e : ℝ}
    {z : Finset ℝ → ℝ → Y.X} {γ : ℝ → Y.X}
    (lim : ∀ t, Tendsto (fun S => z S t)
      (Ultrafilter.of (atTop : Filter (Finset ℝ)) : Filter (Finset ℝ)) (𝓝 (γ t)))
    (h : ∀ S, ∀ s ≥ 0, e*s ∈ S → ∀ m, min s (d m) - C - D ≤ gp (z S (e*s)) (P m) x)
    (s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    min s (d m) - C - D ≤ gp (γ (e*s)) (P m) x := by
  classical
  unfold gp
  have cont : Continuous (fun u => (dist x u + dist x (P m) - dist u (P m))/2) :=
    ((continuous_const.dist continuous_id |>.add continuous_const).sub
      (continuous_id.dist continuous_const)).div_const _
  apply ge_of_tendsto ((cont.tendsto _).comp (lim (e*s)))
  apply Eventually.filter_mono (Ultrafilter.of_le _)
  filter_upwards [eventually_ge_atTop ({e*s} : Finset ℝ)] with S ht
  exact h S s hs (ht (Finset.mem_singleton_self _)) m

end Engel.Stage
