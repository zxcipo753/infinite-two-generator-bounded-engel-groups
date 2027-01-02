module

public import Engel.PolarRouting

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

theorem close_shadow (d : dist (A.sh p) (A.sh q) ≤ 0.1) (i : I) :
    dist (A.foot i p) (A.foot i q) < 1 := by
  by_contra! e
  obtain ⟨z,h,a,b,c⟩ := A.halfway e
  unfold gp at h
  linarith [A.foot_close p a,A.foot_close q a,A.tiny.2]

theorem small_leg {w : Z} (e : dist (A.sh p) (A.sh q) ≤ 0.1)
    (u : A.Used i p q) (h : R-1 ≤ A.top i p ∧ R-1 ≤ A.top i q)
    (l : A.Leg i p q w) : dist (A.base (A.sh p)) w ≤ 10 := by
  obtain ⟨s,a,b,rfl⟩ := l
  have n := (A.bounds _ _ _).1.trans a
  have t := A.nearby i p q h.1 h.2 (by linarith [A.close_shadow e i])
  have d := A.radial i p R s (by linarith [A.radius]) le_rfl n (b.trans (A.top_bd _ _))
  rw [A.rim,abs_of_nonneg (sub_nonneg.mpr (b.trans (A.top_bd _ _)))] at d
  have j : dist (A.sh p) (A.foot i p) ≤ 2 := by
    rcases u with k|k|k
    · rw [A.own i p k,dist_self]; norm_num
    · have t := A.close_shadow e i
      rw [A.own i q k] at e
      linarith [dist_triangle_right (A.sh p) (A.foot i p) (A.foot i q)]
    linarith [A.close_shadow e i]
  linarith [A.lip (A.sh p) (A.foot i p),dist_triangle (A.base (A.sh p))
    (A.base (A.foot i p)) (A.ray i p s)]

theorem short_route {w : Z} (d : dist p q ≤ 1/1000) (m : w ∈ A.route p q) : dist p w ≤ 50 := by
  rcases A.short p q d with ⟨l,r,h⟩|⟨i,a,b,e,c,f⟩
  · rcases m with ⟨z,g,_,rfl⟩|⟨i,u,k|k⟩
    · unfold gp at g
      linarith [dist_nonneg (x := z) (y := A.sh q),dist_comm z (A.sh p),A.lip (A.sh p) z,
        dist_triangle p (A.base (A.sh p)) (A.base z)]
    · linarith [A.small_leg l u (h i) k,dist_triangle p (A.base (A.sh p)) w]
    have r' := A.small_leg (by rw [dist_comm]; exact l : dist (A.sh q) (A.sh p) ≤ 0.1)
      (A.used_rev u) (h i).symm k
    linarith [dist_triangle p (A.base (A.sh p)) w,A.lip (A.sh p) (A.sh q),
      dist_triangle (A.base (A.sh p)) (A.base (A.sh q)) w]
  have hp : A.sh p ∈ A.C i := by rw [A.own _ _ a]; exact A.mem _ _
  have hq : A.sh q ∈ A.C i := by rw [A.own _ _ b]; exact A.mem _ _
  rcases m with ⟨z,g,k,rfl⟩|⟨j,u,l⟩
  · obtain ⟨v,hv,t⟩ := A.qc i _ hp _ hq z
    exact (k i ⟨Or.inl a,⟨v,hv,by linarith [A.tiny.2]⟩,Or.inl a,Or.inl b⟩).elim
  have same : i = j := by
    rcases u with h|h|h
    · exact A.unique _ _ _ a h
    · exact A.unique _ _ _ b h
    exact A.apart hp hq h
  subst j
  obtain ⟨n,k⟩ := A.bounds i p q
  have m := (A.bounds i q p).2
  rw [A.symm] at m
  have left := A.radial i p (A.top i p) (A.meet i p q) (n.trans k) a.le n (k.trans a.le)
  rw [e,abs_of_nonneg (sub_nonneg.mpr k)] at left
  rcases l with ⟨s,v,t,rfl⟩|⟨s,v,t,rfl⟩
  · have h := A.radial i p (A.top i p) s (n.trans k) a.le (n.trans v) (t.trans a.le)
    rw [e,abs_of_nonneg (sub_nonneg.mpr t)] at h; linarith
  rw [A.symm] at v
  have h := A.radial i q (A.meet i p q) s n (m.trans b.le) (n.trans v) (t.trans b.le)
  rw [abs_of_nonpos (sub_nonpos.mpr v)] at h
  linarith [A.join i p q _ n le_rfl,
    dist_triangle p (A.ray i p (A.meet i p q)) (A.ray i q s),
    dist_triangle (A.ray i p (A.meet i p q)) (A.ray i q (A.meet i p q)) (A.ray i q s)]

end Atlas
end Engel.Cone
