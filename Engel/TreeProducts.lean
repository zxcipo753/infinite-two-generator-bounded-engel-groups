module

public import Engel.ConeFourPoint

@[expose] public section

namespace Engel.Cone.Tree
variable {I X : Type} [MetricSpace X] (o : X) (z : I → X)

/-- Maximize the least product along a path, admitting its possible
interior indices one at a time. The list may have repetitions. -/
noncomputable def via : List I → I → I → ℝ
  | [], i, j => gp (z i) (z j) o
  | k::s, i, j => max (via s i j) (min (via s i k) (via s j k))

theorem via_comm (s : List I) (i j) : via o z s i j = via o z s j i := by
  induction s with
  | nil => exact gp_comm _ _ _
  | cons k s ih => rw [via,via,ih,min_comm]

theorem via_ge (s : List I) (i j) : gp (z i) (z j) o ≤ via o z s i j := by
  induction s with
  | nil => exact le_rfl
  | cons k s ih => exact le_max_of_le_left ih

theorem via_le (s : List I) (i j) : via o z s i j ≤ dist o (z i) := by
  induction s generalizing j with
  | nil =>
    rw [via,gp]
    linarith [dist_triangle o (z i) (z j)]
  | cons k s ih => exact max_le (ih j) ((min_le_left _ _).trans (ih k))

theorem via_self (s : List I) (i) : via o z s i i = dist o (z i) := by
  apply le_antisymm (via_le _ _ _ _ _)
  have h := via_ge o z s i i
  rw [gp,dist_self] at h
  linarith

theorem via_error {D : ℝ} (hd : 0 ≤ D) (hyp : Hyperbolic X D) (s : List I) (i j) :
    via o z s i j ≤ gp (z i) (z j) o + s.length * D := by
  induction s generalizing i j with
  | nil => simp [via]
  | cons k s ih =>
    rw [via,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine max_le (by linarith [ih i j]) ?_
    have h := hyp (z i) (z j) (z k) o
    rw [sub_le_iff_le_add,min_le_iff] at h
    rcases h with h|h
    · exact (min_le_left _ _).trans (by linarith [ih i k])
    exact (min_le_right _ _).trans (by linarith [ih j k])

/-- Old pivots stay valid after adding a new one. Think of the
inequalities as reachability at the common threshold t. -/
theorem via_link (s : List I) (i j k) (hk : k ∈ s) (t : ℝ)
    (a : t ≤ via o z s i k) (b : t ≤ via o z s j k) : t ≤ via o z s i j := by
  induction s generalizing i j with
  | nil => simp at hk
  | cons w s ih =>
    rw [via,le_max_iff,le_min_iff] at a b ⊢
    rcases List.mem_cons.mp hk with rfl|hk
    · exact Or.inr ⟨a.elim id And.left,b.elim id And.left⟩
    have step (i) (h : t ≤ via o z s i k) (g : t ≤ via o z s k w) :
        t ≤ via o z s i w := ih i w hk h (by rwa [via_comm])
    rcases a with a|⟨a,c⟩ <;> rcases b with b|⟨b,d⟩
    · exact Or.inl (ih _ _ hk a b)
    · exact Or.inr ⟨step _ a d,b⟩
    · exact Or.inr ⟨a,step _ b c⟩
    exact Or.inr ⟨a,b⟩

structure Chart (I X : Type) [MetricSpace X] where
  root : X
  endpt : I → X
  pivots : List I
  all : ∀ i, i ∈ pivots

namespace Chart
variable (A : Chart I X)

noncomputable def branch (i j) := via A.root A.endpt A.pivots i j

theorem lower (i j) : 0 ≤ A.branch i j :=
  le_trans (by
    unfold gp
    linarith [dist_triangle (A.endpt i) A.root (A.endpt j),dist_comm (A.endpt i) A.root])
    (via_ge A.root A.endpt A.pivots i j)

theorem link (i j k) : min (A.branch i k) (A.branch j k) ≤ A.branch i j :=
  via_link _ _ _ _ _ _ (A.all k) _ (min_le_left _ _) (min_le_right _ _)

end Chart
end Engel.Cone.Tree
