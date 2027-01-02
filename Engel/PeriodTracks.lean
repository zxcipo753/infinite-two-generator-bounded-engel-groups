module

public import Engel.TreeArcs

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {g h : Words} {a c k : ℤ} {x y z p q : Point}

noncomputable def period (i : Bool) (b : ℕ) := (tape i b).length * unit

noncomputable def site (i : Bool) (b : ℕ) (g : Words) (a : ℤ) := vertex (g * initial i b ^ a)

def track (i : Bool) (b : ℕ) (g : Words) := {p : Point | ∃ a c : ℤ, a ≤ c ∧
  p ∈ arc (site i b g a) (site i b g c)}

theorem period_pos (i : Bool) (b : ℕ) : 0 < period i b := by
  rw [period,tape_length]
  exact mul_pos (by positivity) unit_pos

theorem site_zero (i : Bool) (b : ℕ) (g : Words) : site i b g 0 = vertex g := by
  rw [site,zpow_zero,mul_one]

theorem site_dist (i : Bool) (b : ℕ) (g : Words) (h : a ≤ c) :
    dist (site i b g a) (site i b g c) = ((c:ℝ)-a)*period i b := by
  let n := (c-a).toNat
  have t : c = a + (n:ℤ) := by unfold n; omega
  have e : (c:ℝ)-a = n := by exact_mod_cast (show c-a = (n:ℤ) by omega)
  rw [e,site,site,vertex_dist,t,zpow_add,zpow_natCast,← mul_assoc]
  have f (x y : Words) : span x (x*y) = span 1 y := by simpa only [mul_one] using span_mul x 1 y
  rw [f,← tape_value,cyclic_span (tape_cyclic _ _)]; rfl

theorem site_between (i : Bool) (b : ℕ) (g : Words) (lo : a ≤ k) (hi : k ≤ c) :
    site i b g k ∈ arc (site i b g a) (site i b g c) := by
  change dist _ _ + dist _ _ = dist _ _
  rw [site_dist _ _ _ lo,site_dist _ _ _ hi,site_dist _ _ _ (lo.trans hi)]
  ring

theorem site_mem (i : Bool) (b : ℕ) (g : Words) (a : ℤ) : site i b g a ∈ track i b g :=
  ⟨a,a,le_rfl,arc_left _ _⟩

theorem track_pair (l : x ∈ track i b g) (r : y ∈ track i b g) :
    ∃ a c, a ≤ c ∧ x ∈ arc (site i b g a) (site i b g c) ∧
      y ∈ arc (site i b g a) (site i b g c) := by
  obtain ⟨a,c,le,l⟩ := l
  obtain ⟨m,n,h,r⟩ := r
  exact ⟨min a m,max c n,by omega,arc_sub (site_between _ _ _ (by omega) (by omega))
    (site_between _ _ _ (by omega) (by omega)) l,arc_sub (site_between _ _ _ (by omega) (by omega))
    (site_between _ _ _ (by omega) (by omega)) r⟩

theorem track_arc (l : x ∈ track i b g) (r : y ∈ track i b g) : arc x y ⊆ track i b g := by
  obtain ⟨a,c,h,m,n⟩ := track_pair l r
  exact fun _ k => ⟨a,c,h,arc_sub m n k⟩

theorem track_cell (l : p ∈ track i b g) :
    ∃ a : ℤ, p ∈ arc (site i b g a) (site i b g (a+1)) := by
  obtain ⟨a,c,h,m⟩ := l
  obtain ⟨n,t⟩ : ∃ n : ℕ, c = a+n := ⟨(c-a).toNat,by omega⟩
  subst c
  clear h
  induction n generalizing a with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at m
    exact ⟨a,arc_sub (arc_left _ _) (arc_left _ _) m⟩
  | succ n ih =>
    push_cast at m
    rcases arc_cut (site_between i b g (k := a+1) (by omega) (by omega)) _ m with z|z
    · exact ⟨a,z⟩
    exact ih (a+1) (by rw [show a+1+(n:ℤ) = a+(n+1) by omega]; exact z)

theorem track_closed (i : Bool) (b : ℕ) (g : Words) : IsClosed (track i b g) := by
  apply isClosed_of_closure_subset
  intro p hp
  let z := site i b g 0
  obtain ⟨n,h⟩ := exists_nat_gt ((dist z p + 1) / period i b)
  rw [div_lt_iff₀ (period_pos _ _)] at h
  let X := site i b g (-(n:ℤ))
  let Y := site i b g n
  have inc : track i b g ∩ Metric.ball p 1 ⊆ arc X Y := by
    rintro x ⟨hx,d⟩
    have t : dist z x < n * period i b := by
      linarith [dist_triangle z p x,Metric.mem_ball.mp d,dist_comm x p]
    have le := site_dist i b g (show -(n:ℤ) ≤ 0 by omega)
    have ge := site_dist i b g (show (0:ℤ) ≤ n by omega)
    push_cast at le ge
    obtain ⟨a,v⟩ := track_cell hx
    have lo : -(n:ℤ) ≤ a := by
      by_contra! bad
      have e := site_between i b g (a := a+1) (k := -(n:ℤ)) (c := 0) (by omega) (by omega)
      have w := site_between i b g (a := a) (k := a+1) (c := 0) (by omega) (by omega)
      have j := arc_sub (arc_left _ _) w v
      change dist _ _ + dist _ _ = _ at j w e v
      unfold z at t
      linarith [dist_comm x (site i b g 0),dist_nonneg (x := x) (y := site i b g (a+1)),
        dist_nonneg (x := site i b g (a+1)) (y := site i b g (-(n:ℤ)))]
    have hi : a+1 ≤ (n:ℤ) := by
      by_contra! bad
      have e := site_between i b g (a := 0) (k := n) (c := a) (by omega) (by omega)
      have w := site_between i b g (a := 0) (k := a) (c := a+1) (by omega) (by omega)
      have j := arc_sub w (arc_right _ _) v
      change dist _ _ + dist _ _ = _ at j w e v
      unfold z at t
      linarith [dist_nonneg (x := site i b g a) (y := x),
        dist_nonneg (x := site i b g n) (y := site i b g a)]
    exact arc_sub (site_between _ _ _ lo (by omega)) (site_between _ _ _ (by omega) hi) v
  refine ⟨-(n:ℤ),n,by omega,closure_minimal inc (arc_isClosed X Y) ?_⟩
  rw [Metric.mem_closure_iff] at hp ⊢
  intro ε he
  obtain ⟨x,hx,d⟩ := hp (min ε 1) (by positivity)
  exact ⟨x,⟨hx,Metric.mem_ball.mpr (by rw [dist_comm]; exact (lt_min_iff.mp d).2)⟩,
    (lt_min_iff.mp d).1⟩

end Engel.Cayley
