module

public import Engel.TreeProducts

@[expose] public section

namespace Engel.Cone.Tree.Chart
variable {I X : Type} [MetricSpace X] (A : Chart I X)

structure Site where
  i : I
  h : ℝ
  lo : 0 ≤ h
  hi : h ≤ dist A.root (A.endpt i)

noncomputable def common (x y : A.Site) := min (min x.h y.h) (A.branch x.i y.i)

theorem common_le (x y : A.Site) : A.common x y ≤ x.h :=
  (min_le_left _ _).trans (min_le_left _ _)

theorem common_nn (x y : A.Site) : 0 ≤ A.common x y :=
  le_min (le_min x.lo y.lo) (A.lower _ _)

theorem common_comm (x y : A.Site) : A.common x y = A.common y x := by
  unfold common branch
  rw [via_comm,min_comm x.h]

theorem common_self (x : A.Site) : A.common x x = x.h := by
  unfold common branch
  rw [via_self,min_self,min_eq_left x.hi]

theorem common_link (x y z : A.Site) : min (A.common x z) (A.common y z) ≤ A.common x y := by
  apply le_min (le_min ((min_le_left _ _).trans (A.common_le _ _))
    ((min_le_right _ _).trans (A.common_le _ _)))
  exact (min_le_min (min_le_right _ _) (min_le_right _ _)).trans (A.link x.i y.i z.i)

noncomputable def gap (x y : A.Site) := x.h+y.h-2*A.common x y

theorem gap_comm (x y : A.Site) : A.gap x y = A.gap y x := by
  unfold gap
  rw [common_comm,add_comm]

theorem triangle (x y z : A.Site) : A.gap x z ≤ A.gap x y + A.gap y z := by
  have h := A.common_link x z y
  rw [A.common_comm z y,min_le_iff] at h
  have l := A.common_le y x
  rw [A.common_comm y x] at l
  unfold gap
  rcases h with h|h <;> linarith [A.common_le y z]

noncomputable instance siteMetric : PseudoMetricSpace A.Site where
  dist := A.gap
  dist_self x := by unfold gap; rw [common_self]; ring
  dist_comm := A.gap_comm
  dist_triangle := A.triangle

abbrev Space := SeparationQuotient A.Site

noncomputable def pt (x : A.Site) : A.Space := SeparationQuotient.mk x

theorem metric (x y : A.Site) : dist (A.pt x) (A.pt y) = A.gap x y := rfl

theorem names (x : A.Space) : ∃ a : A.Site, A.pt a = x :=
  Quotient.exists_rep x

theorem zero_hyperbolic : Hyperbolic A.Space 0 := by
  intro x y z w
  obtain ⟨a,rfl⟩ := A.names x
  obtain ⟨b,rfl⟩ := A.names y
  obtain ⟨c,rfl⟩ := A.names z
  obtain ⟨d,rfl⟩ := A.names w
  have h (i j : A.Site) : (i.h + j.h - A.gap i j)/2 = A.common i j := by unfold gap; ring
  have root (i j k : A.Site) :
      min ((i.h+k.h-A.gap i k)/2) ((j.h+k.h-A.gap j k)/2) - 0 ≤ (i.h+j.h-A.gap i j)/2 := by
    rw [h,h,h,sub_zero]; exact A.common_link _ _ _
  have e := distance_four A.gap Site.h A.gap_comm root a b c d
  rw [mul_zero] at e
  exact e

theorem down_leg (x y : A.Site) (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ x.h-A.common x y) :
    ∃ w : A.Site, A.gap x w = r ∧ A.gap w y = A.gap x y-r := by
  let w : A.Site := ⟨x.i,x.h-r,by linarith [A.common_nn x y],by linarith [x.hi]⟩
  have h : w.h = x.h-r := rfl
  have a : A.common x w = w.h := by
    unfold common branch
    rw [show w.i = x.i by rfl,via_self,min_eq_right (by linarith : w.h ≤ x.h)]
    exact min_eq_left w.hi
  have b : A.common w y = A.common x y := by
    apply le_antisymm
    · exact min_le_min (min_le_min (by linarith : w.h ≤ x.h) le_rfl) le_rfl
    have e : A.common x y ≤ min x.h y.h := min_le_left _ _
    exact le_min (le_min (by linarith) (e.trans (min_le_right _ _))) (min_le_right _ _)
  refine ⟨w,?_,?_⟩ <;> unfold gap <;> linarith

theorem segments : Segments A.Space := by
  intro x y
  obtain ⟨a,rfl⟩ := A.names x
  obtain ⟨b,rfl⟩ := A.names y
  intro r hr le
  rw [metric] at le
  have e : ∃ w : A.Site, A.gap a w = r ∧ A.gap w b = A.gap a b-r := by
    by_cases h : r ≤ a.h-A.common a b
    · exact A.down_leg a b r hr h
    obtain ⟨w,u,v⟩ := A.down_leg b a (A.gap a b-r) (by linarith)
      (by rw [A.common_comm b a]; unfold gap; linarith)
    exact ⟨w,by rw [gap_comm,v,A.gap_comm b a]; ring,by rw [gap_comm,u]⟩
  obtain ⟨w,u,v⟩ := e
  refine ⟨A.pt w,?_,u,v⟩
  change A.gap a w + A.gap w b = A.gap a b
  linarith

end Engel.Cone.Tree.Chart
