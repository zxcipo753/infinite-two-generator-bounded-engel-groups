module

public import Engel.Routed

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

theorem midpoint_clear (e : ¬ A.Used i p u) (l : dist z y ≤ 0.002)
    (v : A.Near i z (3*D)) (k : 0.5 ≤ dist z (A.foot i p)) :
    A.Clear p u y := by
  intro j d
  have c : j = i := A.shared_lane (y := z) (z := y) (A.near_move d.2.1 (by rw [dist_self]; norm_num))
    (A.near_move v (by linarith [dist_comm z y,A.tiny.2])) d.2.2.1
    (Or.inr (by linarith)) (by linarith [dist_comm z y])
  subst j
  exact e d.1

theorem missed (h : A.Used i p q) (a : ¬ A.Used i p u) (b : ¬ A.Used i q u)
    (l : A.meet i p q ≤ s) (r : s ≤ A.top i p) :
    A.Neighbor p q u (A.ray i p s) := by
  obtain ⟨p',_,c⟩ := A.unused a
  obtain ⟨q',_,d⟩ := A.unused b
  have e : 1 ≤ dist (A.foot i p) (A.foot i q) := by unfold Used at h; rcases h with h|h|h <;> linarith
  have f : dist (A.foot i p) (A.foot i q) ≤ 2 := by
    linarith [dist_triangle_right (A.foot i p) (A.foot i q) (A.foot i u)]
  obtain ⟨z,g,m,j,k⟩ := A.halfway e
  obtain ⟨y,dz,t⟩ := A.project_side g u
  refine ⟨A.base y,?_,?_⟩
  · have nn : 0 ≤ s := (A.bounds _ _ _).1.trans l
    have h₁ := A.nearby i p q (by linarith) (by linarith) (by linarith)
    have h₂ := A.radial i p s R nn (by linarith) (by linarith [A.radius]) le_rfl
    rw [A.rim,abs_of_nonpos (by linarith : s-R ≤ 0)] at h₂
    have w : dist z (A.foot i p) ≤ 3 := by
      by_contra! big
      have v : A.Far i p z := Or.inr (by linarith)
      have y' : A.Far i q z := Or.inr (by linarith)
      have m' := A.near_move m (show dist z z+3*D ≤ 0.02 by rw [dist_self]; linarith [A.tiny.2])
      have k₁ := A.project m' g (by norm_num) v
      rw [gp_comm] at k₁
      have k₂ := A.project m' k₁ (by linarith [A.tiny.2]) y'
      unfold gp at k₂
      linarith [dist_comm (A.foot i p) (A.foot i q),A.tiny.2]
    linarith [dist_triangle (A.ray i p s) (A.base (A.foot i p)) (A.base y),
      A.lip (A.foot i p) y,dist_triangle (A.foot i p) z y,dist_comm (A.foot i p) z]
  rcases t with t|t
  · exact Or.inl (Or.inl ⟨y,t,A.midpoint_clear a dz m j,rfl⟩)
  exact Or.inr (Or.inl ⟨y,t,A.midpoint_clear b dz m k,rfl⟩)

theorem leg_side (h : A.Used i p q) (l : A.meet i p q ≤ s) (r : s ≤ A.top i p)
    (u : Z) : A.Neighbor p q u (A.ray i p s) := by
  have n := (A.bounds _ _ _).1.trans l
  have f := r.trans (A.top_bd i p)
  have left (e : A.Used i p u) (w : A.meet i p u ≤ s+10) :
      A.Neighbor p q u (A.ray i p s) := by
    let t := max s (A.meet i p u)
    have m : t ≤ A.top i p := max_le r (A.bounds _ _ _).2
    have a : s ≤ t := le_max_left _ _
    have b : t ≤ s+10 := max_le (by linarith) w
    exact ⟨_,(A.radial i p s t n f (n.trans a) (m.trans (A.top_bd _ _))).trans
      (abs_le.mpr ⟨by linarith,by linarith⟩),Or.inl
      (Or.inr ⟨i,e,Or.inl ⟨_,le_max_right _ _,m,rfl⟩⟩)⟩
  have jump : A.meet i p u ≤ s+3 ∨ A.meet i q u ≤ s+3 := by
    rw [← min_le_iff]; linarith [A.link i p q u]
  by_cases simple : A.Used i p u ∧ A.meet i p u ≤ s+10
  · exact left simple.1 simple.2
  have near {a b : Z} (e : ¬ A.Used i a b) : R-6 ≤ A.meet i a b := by
    obtain ⟨c,d,t⟩ := A.unused e
    exact A.nearby _ _ _ (by linarith) (by linarith) (by linarith)
  by_cases e : A.Used i q u
  · have pair : s-6 ≤ A.meet i p u ∧ A.meet i q u ≤ s+9 := by
      by_cases z : A.Used i p u
      · have a := not_le.mp (fun w => simple ⟨z,w⟩)
        rcases jump with b|b <;> constructor <;> linarith
      have a := near z
      have b := (A.bounds i q u).2.trans (A.top_bd i q)
      rcases jump with d|d <;> constructor <;> linarith
    let w := min s (A.meet i p u)
    let v := max w (A.meet i q u)
    have wn : 0 ≤ w := le_min n (A.bounds _ _ _).1
    have ws : w ≤ s := min_le_left _ _
    have sl : s-6 ≤ w := le_min (by linarith) pair.1
    have wm : w ≤ A.meet i p u := min_le_right _ _
    have vu : v ≤ A.top i u := by
      apply max_le
      · exact wm.trans (by rw [A.symm]; exact (A.bounds _ _ _).2)
      rw [A.symm]; exact (A.bounds _ _ _).2
    have wv : w ≤ v := le_max_left _ _
    have vl : v ≤ s+9 := max_le (by linarith) pair.2
    refine ⟨A.ray i u v,?_,Or.inr (Or.inr ⟨i,e,Or.inr
      ⟨v,by rw [A.symm]; exact le_max_right _ _,vu,rfl⟩⟩)⟩
    have a := A.radial i p s w n f wn (ws.trans f)
    have b := A.radial i u w v wn (ws.trans f) (wn.trans wv) (vu.trans (A.top_bd _ _))
    rw [abs_of_nonneg (sub_nonneg.mpr ws)] at a
    rw [abs_of_nonpos (sub_nonpos.mpr wv)] at b
    linarith [A.join i p u w wn wm,dist_triangle (A.ray i p s) (A.ray i p w) (A.ray i u v),
      dist_triangle (A.ray i p w) (A.ray i u w) (A.ray i u v)]
  by_cases a : A.Used i p u
  · apply left a
    rcases jump with k|k <;> linarith [near e,(A.bounds i p u).2,A.top_bd i p]
  exact A.missed h a e l r

theorem split {w : Z} (m : w ∈ A.route p q) (u : Z) :
    ∃ v, dist w v ≤ 50 ∧ (v ∈ A.route p u ∨ v ∈ A.route u q) := by
  have H : A.Neighbor p q u w := by
    rcases m with ⟨z,g,c,rfl⟩|⟨i,h,⟨s,l,r,rfl⟩|⟨s,l,r,rfl⟩⟩
    · obtain ⟨y,d,t|t⟩ := A.project_side g u
      · exact A.clear_side g c d t
      exact A.neighbor_rev (A.clear_side (by rwa [gp_comm]) (A.clear_rev c) d t)
    · exact A.leg_side h l r u
    exact A.neighbor_rev (A.leg_side (A.used_rev h) l r u)
  obtain ⟨v,d,r⟩ := H
  exact ⟨v,d,r.imp_right (fun k => A.route_rev k)⟩

end Atlas
end Engel.Cone
