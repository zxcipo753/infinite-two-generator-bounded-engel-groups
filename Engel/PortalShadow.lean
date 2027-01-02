module

public import Engel.ConeAtlas

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

def Near (i : I) (z : X) (r : ℝ) := ∃ w ∈ A.C i, dist z w ≤ r

def Far (i : I) (p : Z) (z : X) := A.top i p < R ∨ 0.2 < dist z (A.foot i p)

def Used (i : I) (p q : Z) :=
  A.top i p < R ∨ A.top i q < R ∨ 1 ≤ dist (A.foot i p) (A.foot i q)

def Deep (i : I) (p q : Z) (z : X) :=
  A.Used i p q ∧ A.Near i z 0.02 ∧ A.Far i p z ∧ A.Far i q z

def Clear (p q : Z) (z : X) := ∀ i, ¬ A.Deep i p q z

theorem near_move (h : A.Near i z s) (l : dist y z + s ≤ t) : A.Near i y t := by
  obtain ⟨v,hv,d⟩ := h
  exact ⟨v,hv,by linarith [dist_triangle y z v]⟩

theorem foot_product (p : Z) (h : A.Near i z s) :
    dist z (A.foot i p)-s-10*D ≤ gp (A.sh p) (A.foot i p) z := by
  obtain ⟨v,hv,d⟩ := h
  have e := A.gate i p v hv
  unfold gp at e ⊢
  linarith [dist_triangle (A.sh p) z v,dist_triangle z v (A.foot i p),
    dist_comm v (A.foot i p),dist_comm (A.sh p) z,dist_comm (A.sh p) (A.foot i p)]

theorem foot_close (p : Z) (h : A.Near i z s) :
    dist z (A.foot i p) ≤ dist z (A.sh p)+s+10*D := by
  have a := A.foot_product p h
  unfold gp at a
  linarith [dist_triangle z (A.sh p) (A.foot i p)]

theorem unused (h : ¬ A.Used i p q) :
    A.top i p = R ∧ A.top i q = R ∧ dist (A.foot i p) (A.foot i q) < 1 :=
  ⟨le_antisymm (A.top_bd _ _) (le_of_not_gt fun e => h (.inl e)),
    le_antisymm (A.top_bd _ _) (le_of_not_gt fun e => h (.inr (.inl e))),
    lt_of_not_ge fun e => h (.inr (.inr e))⟩

theorem push (a : gp x y z ≤ s) (b : s+D < gp x (A.foot i p) z) :
    gp y (A.foot i p) z ≤ s+D :=
  gp_turn A.hyp a b

theorem project (h : A.Near i z 0.02) (l : gp (A.sh p) y z ≤ s)
    (sm : s ≤ 0.01) (f : A.Far i p z) : gp (A.foot i p) y z ≤ s+D := by
  rcases f with k|k
  · rw [← A.own i p k]; linarith [A.tiny.1]
  rw [gp_comm]
  exact A.push l (by linarith [A.foot_product p h,A.tiny.2])

theorem tighten (d : A.Deep i p q z) (l : gp (A.sh p) (A.sh q) z ≤ 0.002) :
    A.Near i z 0.003 := by
  have e := A.project d.2.1 l (by norm_num) d.2.2.1
  rw [gp_comm] at e
  have f := A.project d.2.1 e (by linarith [A.tiny.2]) d.2.2.2
  obtain ⟨v,hv,k⟩ := A.qc i _ (A.mem i q) _ (A.mem i p) z
  exact ⟨v,hv,by linarith [A.tiny.2]⟩

theorem gate_pair (h : A.Near i z 0.02) (l : gp (A.sh p) (A.sh q) z ≤ 0.002)
    (a : A.Clear p q z) :
    (A.top i p = R ∧ dist z (A.foot i p) ≤ 2) ∨
    (A.top i q = R ∧ dist z (A.foot i q) ≤ 2) := by
  by_cases b : A.Used i p q
  · have k := a i
    unfold Deep Far at k
    have := A.top_bd i p
    have := A.top_bd i q
    by_contra! bad
    apply k
    refine ⟨b,h,?_,?_⟩
    · rcases (A.top_bd i p).eq_or_lt with e|e
      · right; linarith [bad.1 e]
      exact Or.inl e
    rcases (A.top_bd i q).eq_or_lt with e|e
    · right; linarith [bad.2 e]
    exact Or.inl e
  obtain ⟨c,d,e⟩ := A.unused b
  by_contra! bad
  have u := A.project h l (by norm_num) (i := i) (Or.inr (by linarith [bad.1 c]))
  rw [gp_comm] at u
  have v := A.project h u (by linarith [A.tiny.2]) (Or.inr (by linarith [bad.2 d]))
  unfold gp at v
  linarith [bad.1 c,bad.2 d,A.tiny.2,dist_comm (A.foot i p) (A.foot i q)]

end Atlas
end Engel.Cone
