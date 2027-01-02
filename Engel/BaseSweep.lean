module

public import Engel.RadialSweep

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

variable {o w v : Z}

theorem clear_gate (h : A.Gap p q o t) (m : A.Used i p q) (c : A.Clear p q z)
    (near : A.Near i z 0.02) (l : gp (A.sh p) (A.sh q) z ≤ 0.002) :
    dist o (A.base z) < t ↔ dist o (A.ray i p (A.top i p)) < t := by
  rcases A.gate_pair near l c with ⟨a,b⟩|⟨a,b⟩
  · apply Iff.symm
    apply A.gap_near h (A.gate_mem m)
    rw [a,A.rim,dist_comm]
    exact (A.lip _ _).trans (by linarith)
  apply Iff.symm
  refine (A.gate_sweep m h).trans (A.gap_near h (A.route_rev (A.gate_mem (A.used_rev m))) ?_)
  rw [a,A.rim,dist_comm]
  exact (A.lip _ _).trans (by linarith)

theorem station_start (h : A.Gap p q o t) (s : A.Station p q (A.sh p) w) :
    dist o w < t ↔ dist o p < t := by
  have g : gp (A.sh p) (A.sh q) (A.sh p) ≤ 0.002 := by rw [gp,dist_self]; linarith
  rcases A.cover p with ⟨a,b⟩|⟨i,c,e⟩
  · rcases s with ⟨_,rfl⟩|⟨j,d,_⟩
    · rw [← a]
    rcases d.2.2.1 with k|k
    · linarith [b j]
    have l := A.foot_close p d.2.1
    rw [dist_self] at l; linarith [A.tiny.2]
  have m : A.Used i p q := Or.inl c
  have near : A.Near i (A.sh p) 0.02 :=
    ⟨_,A.mem i p,by rw [A.own i p c,dist_self]; norm_num⟩
  rcases s with ⟨k,rfl⟩|⟨j,d,k⟩
  · exact (A.clear_gate h m k near g).trans (by rw [e])
  have eq := A.shared_lane (A.near_move near (by rw [dist_self]; norm_num : dist (A.sh p) (A.sh p)+0.02 ≤ 0.03))
    (A.near_move d.2.1 (by rw [dist_self]; norm_num)) (Or.inl c) d.2.2.1
    (by rw [dist_self]; norm_num)
  subst j
  exact (A.station_gate (Or.inr ⟨i,d,k⟩) d h).trans (by rw [e])

theorem station_change (h : A.Gap p q o t) (s : A.Station p q z w) (r : A.Station p q y v)
    (a : gp (A.sh p) (A.sh q) z ≤ 0.001) (b : gp (A.sh p) (A.sh q) y ≤ 0.001)
    (e : dist z y ≤ 0.01) : dist o w < t ↔ dist o v < t := by
  by_cases c : A.Clear p q z
  · have eq : w = A.base z := s.elim And.right (fun ⟨_,d,_⟩ => (c _ d).elim)
    subst w
    rcases r with ⟨_,rfl⟩|⟨i,d,k⟩
    · exact A.gap_near h (Or.inl ⟨_,a,c,rfl⟩) ((A.lip z y).trans (by linarith))
    have near := A.near_move (A.tighten d (by linarith)) (show dist z y+0.003 ≤ 0.02 by linarith)
    exact (A.clear_gate h d.1 c near (by linarith)).trans
      (A.station_gate (Or.inr ⟨i,d,k⟩) d h).symm
  unfold Clear at c
  push Not at c
  obtain ⟨i,d⟩ := c
  apply (A.station_gate s d h).trans
  rcases r with ⟨k,rfl⟩|⟨j,f,k⟩
  · have near := A.near_move (A.tighten d (by linarith))
      (show dist y z+0.003 ≤ 0.02 by linarith [dist_comm y z])
    exact (A.clear_gate h d.1 k near (by linarith)).symm
  have eq := A.deep_eq d f e
  subst j
  exact (A.station_gate (Or.inr ⟨i,f,k⟩) f h).symm

theorem sweep (p q : Z) (t : ℝ) (l : 0 ≤ t) (r : t ≤ dist p q) :
    ∃ w ∈ A.route p q, |dist p w-t| ≤ 50 := by
  by_contra! h
  change A.Gap p q p t at h
  have chord (z : X) (k : dist (A.sh p) z + dist z (A.sh q) = dist (A.sh p) (A.sh q)) :
      gp (A.sh p) (A.sh q) z ≤ 0.001 := by rw [gp,dist_comm z]; linarith
  have walk (n : ℕ) (z : X) (a : dist (A.sh p) z + dist z (A.sh q) = dist (A.sh p) (A.sh q))
      (b : dist (A.sh p) z ≤ n*0.01) (w : Z) (s : A.Station p q z w) :
      dist p w < t ↔ dist p p < t := by
    induction n generalizing z w with
    | zero =>
      have : A.sh p = z := dist_eq_zero.mp (le_antisymm (by push_cast at b; linarith) dist_nonneg)
      subst z; exact A.station_start h s
    | succ n ih =>
      by_cases d : dist (A.sh p) z ≤ n*0.01
      · exact ih _ a d _ s
      obtain ⟨u,k,e,g⟩ := A.seg (A.sh p) z (n*0.01) (by positivity) (by linarith)
      have f : dist (A.sh p) u + dist u (A.sh q) = dist (A.sh p) (A.sh q) := by
        linarith [dist_triangle (A.sh p) u (A.sh q),dist_triangle u z (A.sh q)]
      obtain ⟨v,r⟩ := A.station p q u
      exact (A.station_change h s r (chord z a) (chord u f)
        (by push_cast at b; linarith [dist_comm z u])).trans (ih u f e.le v r)
  obtain ⟨v,k⟩ := A.station p q (A.sh q)
  obtain ⟨n,m⟩ := exists_nat_gt (100*dist (A.sh p) (A.sh q))
  have e := walk n (A.sh q) (by rw [dist_self,add_zero]) (by linarith) v k
  have pos : 0 < t := by
    by_contra! bad
    obtain ⟨u,j⟩ := A.station p q (A.sh p)
    have m : p ∈ A.route p q := by
      rcases A.cover p with ⟨f,b⟩|⟨i,c,d⟩
      · rcases j with ⟨a,_⟩|⟨i,d,_⟩
        · exact Or.inl ⟨_,chord _ (by rw [dist_self,zero_add]),a,f.symm⟩
        rcases d.2.2.1 with x|x
        · linarith [b i]
        linarith [A.foot_close p d.2.1,dist_self (A.sh p),A.tiny.2]
      have y := A.gate_mem (p := p) (q := q) (i := i) (Or.inl c)
      rw [d] at y; exact y
    have a := h _ m
    rw [dist_self,show t=0 by linarith,sub_zero,abs_zero] at a; linarith
  exact (not_lt.mpr r) ((A.station_start (A.gap_rev h) (A.station_rev k)).mp
    (e.mpr (by rw [dist_self]; exact pos)))

include A in
theorem global_bound : Hyperbolic Z (10^5) :=
  Preferred.hyperbolic ⟨A.route,A.short_route,A.split,A.cut,A.sweep⟩

end Atlas
end Engel.Cone
