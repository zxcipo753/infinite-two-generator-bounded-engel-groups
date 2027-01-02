module

public import Engel.PortalMiddle

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

def Leg (i : I) (p q w : Z) := ∃ s, A.meet i p q ≤ s ∧ s ≤ A.top i p ∧ A.ray i p s = w

def route (p q : Z) : Set Z :=
  {w | (∃ z, gp (A.sh p) (A.sh q) z ≤ 0.001 ∧ A.Clear p q z ∧ A.base z = w) ∨
    ∃ i, A.Used i p q ∧ (A.Leg i p q w ∨ A.Leg i q p w)}

theorem used_rev (h : A.Used i p q) : A.Used i q p := by
  unfold Used at *
  rw [dist_comm]; tauto

theorem clear_rev (h : A.Clear p q z) : A.Clear q p z :=
  fun _ ⟨a,b,c,d⟩ => h _ ⟨A.used_rev a,b,d,c⟩

theorem route_rev {w : Z} (h : w ∈ A.route p q) : w ∈ A.route q p := by
  rcases h with ⟨z,a,b,c⟩|⟨i,a,b⟩
  · exact Or.inl ⟨z,by rwa [gp_comm],A.clear_rev b,c⟩
  exact Or.inr ⟨i,A.used_rev a,b.symm⟩

theorem gate_mem (h : A.Used i p q) : A.ray i p (A.top i p) ∈ A.route p q :=
  Or.inr ⟨i,h,Or.inl ⟨_,(A.bounds i p q).2,le_rfl,rfl⟩⟩

theorem project_side (g : gp (A.sh p) (A.sh q) z ≤ 0.001) (u : Z) :
    ∃ y, dist z y ≤ 0.002 ∧
      (gp (A.sh p) (A.sh u) y ≤ 0.001 ∨ gp (A.sh q) (A.sh u) y ≤ 0.001) := by
  have move (a b : X) (e : gp a b z ≤ 0.001+D) :
      ∃ y, dist z y ≤ 0.002 ∧ gp a b y ≤ 0.001 := by
    obtain ⟨w,h,d⟩ := chord_point A.hyp (A.seg a b) z
    change dist a w + dist w b = dist a b at h
    exact ⟨w,by linarith [A.tiny.2,dist_comm z w],by rw [gp,dist_comm w a]; linarith⟩
  have hyp := A.hyp (A.sh p) (A.sh q) (A.sh u) z
  rw [sub_le_iff_le_add,min_le_iff] at hyp
  rcases hyp with h|h
  · obtain ⟨w,d,k⟩ := move _ _ (h.trans (by linarith))
    exact ⟨w,d,Or.inl k⟩
  obtain ⟨w,d,k⟩ := move _ _ (h.trans (by linarith))
  exact ⟨w,d,Or.inr k⟩

def Neighbor (p q u w : Z) :=
  ∃ v, dist w v ≤ 50 ∧ (v ∈ A.route p u ∨ v ∈ A.route q u)

theorem neighbor_rev {w : Z} (h : A.Neighbor p q u w) : A.Neighbor q p u w := by
  obtain ⟨v,d,k⟩ := h
  exact ⟨v,d,k.symm⟩

theorem clear_side (a : gp (A.sh p) (A.sh q) z ≤ 0.001) (b : A.Clear p q z)
    (l : dist z y ≤ 0.002) (m : gp (A.sh p) (A.sh u) y ≤ 0.001) :
    A.Neighbor p q u (A.base z) := by
  by_cases c : A.Clear p u y
  · exact ⟨_,(A.lip z y).trans (by linarith),Or.inl (Or.inl ⟨y,m,c,rfl⟩)⟩
  unfold Clear at c
  push Not at c
  obtain ⟨i,d⟩ := c
  have near := A.near_move (A.tighten d (by linarith)) (show dist z y+0.003 ≤ 0.02 by linarith)
  rcases A.gate_pair near (by linarith : gp (A.sh p) (A.sh q) z ≤ 0.002) b with ⟨r,e⟩|⟨r,e⟩
  · have k := A.gate_mem d.1
    rw [r,A.rim] at k
    exact ⟨_,(A.lip _ _).trans (by linarith : dist z (A.foot i p) ≤ 50),Or.inl k⟩
  by_cases f : A.Used i q u
  · have k := A.gate_mem f
    rw [r,A.rim] at k
    exact ⟨_,(A.lip _ _).trans (by linarith : dist z (A.foot i q) ≤ 50),Or.inr k⟩
  obtain ⟨_,t,v⟩ := A.unused f
  have k := A.route_rev (A.gate_mem (A.used_rev d.1))
  rw [t,A.rim] at k
  exact ⟨_,(A.lip z (A.foot i u)).trans (by linarith [dist_triangle z (A.foot i q) (A.foot i u)]),
    Or.inl k⟩

end Atlas
end Engel.Cone
