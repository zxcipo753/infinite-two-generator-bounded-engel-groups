module

public import Engel.ShortRouting

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

def Gap (p q o : Z) (t : ℝ) := ∀ w ∈ A.route p q, 50 < |dist o w-t|

variable {o w v : Z}

theorem gap_rev (h : A.Gap p q o t) : A.Gap q p o t :=
  fun _ m => h _ (A.route_rev m)

theorem gap_near (h : A.Gap p q o t) (m : w ∈ A.route p q) (d : dist w v ≤ 20) :
    dist o w < t ↔ dist o v < t := by
  rcases lt_abs.mp (h w m) with e|e <;> constructor <;> intro a <;>
    linarith [dist_triangle o w v,dist_triangle_right o w v]

theorem leg_sweep (e : A.Used i p q) (h : A.Gap p q o t)
    (l : A.meet i p q ≤ s) (r : s ≤ A.top i p) :
    dist o (A.ray i p s) < t ↔ dist o (A.ray i p (A.meet i p q)) < t := by
  obtain ⟨n,k⟩ := exists_nat_gt (s-A.meet i p q)
  have f : ∀ n : ℕ, ∀ s, A.meet i p q ≤ s → s ≤ A.top i p → s-A.meet i p q ≤ n →
      (dist o (A.ray i p s) < t ↔ dist o (A.ray i p (A.meet i p q)) < t) := by
    intro n
    induction n with
    | zero =>
      intro a u _ y
      rw [show a = A.meet i p q by push_cast at y; linarith]
    | succ n ih =>
      intro a u v y
      let b := max (A.meet i p q) (a-1)
      have b₁ : A.meet i p q ≤ b := le_max_left _ _
      have b₂ : b ≤ a := max_le u (by linarith)
      have b₃ : a-1 ≤ b := le_max_right _ _
      have b₄ : b ≤ n+A.meet i p q := max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by push_cast at y; linarith)
      have j := (A.bounds i p q).1
      have m : A.ray i p a ∈ A.route p q := Or.inr ⟨_,e,Or.inl ⟨a,u,v,rfl⟩⟩
      refine (A.gap_near h m (v := A.ray i p b) ?_).trans (ih b b₁ (b₂.trans v) (by linarith))
      exact (A.radial i p a b (j.trans u) (v.trans (A.top_bd _ _)) (j.trans b₁)
        (b₂.trans (v.trans (A.top_bd _ _)))).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  exact f n s l r k.le

theorem gate_sweep (e : A.Used i p q) (h : A.Gap p q o t) :
    dist o (A.ray i p (A.top i p)) < t ↔ dist o (A.ray i q (A.top i q)) < t := by
  have a := A.leg_sweep e h (A.bounds i p q).2 le_rfl
  have b := A.leg_sweep (A.used_rev e) (A.gap_rev h) (A.bounds i q p).2 le_rfl
  rw [A.symm i q p] at b
  have m : A.ray i p (A.meet i p q) ∈ A.route p q :=
    Or.inr ⟨i,e,Or.inl ⟨_,le_rfl,(A.bounds _ _ _).2,rfl⟩⟩
  exact a.trans ((A.gap_near h m
    ((A.join i p q _ (A.bounds _ _ _).1 le_rfl).trans (by norm_num))).trans b.symm)

def Station (p q : Z) (z : X) (w : Z) :=
  (A.Clear p q z ∧ w = A.base z) ∨
   ∃ i, A.Deep i p q z ∧ (w = A.ray i p (A.top i p) ∨ w = A.ray i q (A.top i q))

theorem station (p q : Z) (z : X) : ∃ w, A.Station p q z w := by
  by_cases a : A.Clear p q z
  · exact ⟨_,Or.inl ⟨a,rfl⟩⟩
  unfold Clear at a
  push Not at a
  obtain ⟨i,h⟩ := a
  exact ⟨_,Or.inr ⟨i,h,Or.inl rfl⟩⟩

theorem station_rev (k : A.Station p q z w) : A.Station q p z w := by
  rcases k with ⟨c,h⟩|⟨i,⟨a,b,c,d⟩,h⟩
  · exact Or.inl ⟨A.clear_rev c,h⟩
  exact Or.inr ⟨i,⟨A.used_rev a,b,d,c⟩,h.symm⟩

theorem station_gate (k : A.Station p q z w) (d : A.Deep i p q z) (h : A.Gap p q o t) :
    dist o w < t ↔ dist o (A.ray i p (A.top i p)) < t := by
  rcases k with ⟨c,_⟩|⟨j,e,a⟩
  · exact (c i d).elim
  have eq := A.deep_eq e d (by rw [dist_self]; norm_num)
  subst j
  rcases a with rfl|rfl
  · exact Iff.rfl
  exact (A.gate_sweep d.1 h).symm

end Atlas
end Engel.Cone
