module

public import Engel.GeodesicTravel

@[expose] public section

namespace Engel.Cone
open Metric
variable {Y : Stage} [ProperSpace Y.X] {S : Set Y.X} {D r α s : ℝ}

/-- Closed metric neighbourhood, for a nonempty core. -/
def collar {X : Type} [MetricSpace X] (S : Set X) (r : ℝ) := {x | infDist x S ≤ r}

omit [ProperSpace Y.X] in
theorem collar_closed (S : Set Y.X) (r : ℝ) : IsClosed (collar S r) :=
  isClosed_le (continuous_infDist_pt S) continuous_const

theorem inward (seg : Y.Segments) (ne : S.Nonempty) (hs : 0 ≤ s) (sr : s ≤ r)
    {x : Y.X} (hx : x ∈ collar S r) :
    ∃ p ∈ collar S (r-s), Travel (collar S r) x p (dist x p) ∧ dist x p ≤ s := by
  obtain ⟨a,ha,e⟩ := exists_mem_closure_infDist_eq_dist ne x
  change infDist x S ≤ r at hx
  have hm : 0 ≤ min s (dist x a) := le_min hs dist_nonneg
  obtain ⟨p,_,u,v⟩ := seg x a _ hm (min_le_right _ _)
  have comp (z : Y.X) : infDist z S ≤ dist z a := by
    rw [← infDist_closure]; exact infDist_le_dist_of_mem ha
  refine ⟨p,(comp p).trans ?_,Stage.segment_travel seg x p _ ?_,u.trans_le (min_le_left _ _)⟩
  · rw [v]
    rcases le_total s (dist x a) with k|k
    · rw [min_eq_left k]; linarith
    rw [min_eq_right k]; linarith
  intro z hz
  apply (comp z).trans
  linarith [dist_triangle z p a,dist_nonneg (x := x) (y := z)]

theorem collar_dist (seg : Y.Segments) (ne : S.Nonempty) (hr : 0 ≤ r) (x : Y.X) :
    infDist x (collar S r) ≤ max 0 (infDist x S - r) := by
  rcases le_total (infDist x S) r with h|h
  · rw [infDist_zero_of_mem (show x ∈ collar S r from h)]; exact le_max_left _ _
  obtain ⟨a,ha,e⟩ := exists_mem_closure_infDist_eq_dist ne x
  obtain ⟨p,_,u,v⟩ := seg x a (infDist x S-r) (by linarith) (by linarith)
  have hp : infDist p S ≤ dist p a := by
    rw [← infDist_closure]; exact infDist_le_dist_of_mem ha
  exact (infDist_le_dist_of_mem (show p ∈ collar S r by show infDist p S ≤ r; linarith)).trans
    (u.trans_le (le_max_right _ _))

/-- A geodesic joining two points in the neighbourhood can stray
from it by at most two hyperbolicity constants. -/
theorem collar_depth (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D) (ne : S.Nonempty) (closed : IsClosed S)
    (qc : ∀ a ∈ S, ∀ b ∈ S, ∀ z, infDist z S ≤ gp a b z + α) (room : α ≤ r)
    {x y : Y.X} (hx : x ∈ collar S r) (hy : y ∈ collar S r) (z : Y.X) :
    infDist z S ≤ gp x y z + 2*D + r := by
  obtain ⟨a,ha,e⟩ := closed.exists_infDist_eq_dist ne x
  obtain ⟨b,hb,f⟩ := closed.exists_infDist_eq_dist ne y
  change infDist x S ≤ r at hx
  change infDist y S ≤ r at hy
  by_contra! bad
  have ca : gp x y z + D < gp x a z := by
    have h : infDist z S ≤ gp x a z + r := by
      unfold gp
      linarith [infDist_le_dist_of_mem (x := z) ha,dist_triangle z x a]
    linarith
  have cb : gp x y z + D + D < gp y b z := by
    have h : infDist z S ≤ gp y b z + r := by
      unfold gp
      linarith [infDist_le_dist_of_mem (x := z) hb,dist_triangle z y b]
    linarith
  have m := gp_turn hyp (le_refl (gp x y z)) ca
  linarith [gp_turn hyp m cb,qc a ha b hb z]

theorem collar_path (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (ne : S.Nonempty) (closed : IsClosed S)
    (qc : ∀ a ∈ S, ∀ b ∈ S, ∀ z, infDist z S ≤ gp a b z + α)
    (room : α+2*D ≤ r) (hr : 2*D ≤ r)
    {x y : Y.X} (hx : x ∈ collar S r) (hy : y ∈ collar S r) :
    ∃ u, Travel (collar S r) x y u ∧ u ≤ dist x y + 8*D := by
  obtain ⟨p,hp,px,a⟩ := inward seg ne (by linarith) hr hx
  obtain ⟨q,hq,qy,b⟩ := inward seg ne (by linarith) hr hy
  have middle : Travel (collar S r) p q (dist p q) := by
    apply Stage.segment_travel seg
    intro z hz
    have h := collar_depth hyp hd ne closed qc (by linarith : α ≤ r-2*D) hp hq z
    change infDist z S ≤ r
    unfold gp at h
    linarith [dist_comm z p]
  refine ⟨_,(px.join middle).join qy.reverse,?_⟩
  linarith [dist_triangle p x q,dist_triangle x y q,dist_comm p x]

/-- Both the quasiconvexity and the intrinsic path bound required of
the cone pieces follow from quasiconvexity of the closed core. -/
theorem strong_collar (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (ne : S.Nonempty) (closed : IsClosed S)
    (qc : ∀ a ∈ S, ∀ b ∈ S, ∀ z, infDist z S ≤ gp a b z + α)
    (room : α+2*D ≤ r) (hr : 2*D ≤ r) : Strong D (collar S r) := by
  have path := fun x (hx : x ∈ collar S r) y (hy : y ∈ collar S r) =>
    collar_path seg hyp hd ne closed qc room hr hx hy
  obtain ⟨x,hx⟩ := (show ∃ x, x ∈ S from ne)
  refine ⟨⟨x,show infDist x S ≤ r by rw [infDist_zero_of_mem hx]; linarith⟩,?_,?_,?_⟩
  · intro a ha b hb
    obtain ⟨u,w,_⟩ := path a ha b hb
    exact ⟨u,w⟩
  · intro a ha b hb
    obtain ⟨_,w,h⟩ := path a ha b hb
    exact w.upper.trans h
  intro a ha b hb z
  apply (collar_dist seg ne (by linarith : 0 ≤ r) z).trans
  exact max_le (by linarith [Stage.gp_nonneg a b z])
    (by linarith [collar_depth hyp hd ne closed qc (by linarith : α ≤ r) ha hb z])

end Engel.Cone
