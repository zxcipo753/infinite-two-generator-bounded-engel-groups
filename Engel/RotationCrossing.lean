module

public import Engel.BalancedTurns

@[expose] public section

namespace Engel.Stage.Rotors
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ}
  {J : Subgroup Y.G} {x y o u v : Y.X}

/-- Comparison of the signed distances to the two ends. -/
def Before (x y u v : Y.X) : Prop :=
  dist x u - dist y u ≤ dist x v - dist y v

/-- Short exterior edges have an actual endpoint. Internal edges
join separated apices, so the other cross sum cannot dominate unless
the edge is short. -/
theorem Mark.four (hu : R.Mark x y u) (hv : R.Mark x y v)
    (edge : u = x ∨ v = y ∨ 2*ρ ≤ dist u v) (h : Before x y u v) :
    dist x v + dist y u ≤ dist x y + dist u v + 2*D := by
  rcases edge with rfl|rfl|gap
  · linarith [R.delta,dist_comm y u]
  · linarith [R.delta,dist_comm v u]
  have m := R.hyp x v u y
  unfold gp at m
  have p := hu.product
  have q := hv.product
  unfold gp at p q
  unfold Before at h
  rw [sub_le_iff_le_add,min_le_iff] at m
  rcases m with a|a <;> linarith [R.delta,R.scale,dist_comm u x,dist_comm u y,
    dist_comm v y,dist_comm v x,dist_comm y x,dist_comm v u]

theorem Before.first (x y v : Y.X) : Before x y x v := by
  unfold Before
  rw [dist_self]; linarith [dist_triangle y x v]

theorem Before.last (x y u : Y.X) : Before x y u y := by
  unfold Before
  rw [dist_self]; linarith [dist_triangle x y u]

theorem Before.cross {n : ℕ} {w : ℕ → Y.X} (s : w 0 = x) (e : w (n+1) = y) (o : Y.X) :
    ∃ i < n+1, Before x y (w i) o ∧ Before x y o (w (i+1)) := by
  classical
  have ex : ∃ i, Before x y o (w (i+1)) := ⟨n,by rw [e]; exact last _ _ _⟩
  have le := Nat.find_min' ex (m := n) (by rw [e]; exact last _ _ _)
  refine ⟨_,Nat.lt_succ_of_le le,?_,Nat.find_spec ex⟩
  by_cases z : Nat.find ex = 0
  · rw [z,s]; exact first _ _ _
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero z
  rw [hi]
  exact le_of_not_ge (Nat.find_min ex (m := i) (by omega))

/-- Across a correctly oriented edge the distance to the third vertex
can be estimated at both ends, with no error proportional to the
number of intervening rotations. -/
theorem Before.cross_sum (hu : R.Mark x y u) (hv : R.Mark x y v)
    (edge : u = x ∨ v = y ∨ 2*ρ ≤ dist u v)
    (l : Before x y u o) (r : Before x y o v) :
    2*dist o u + dist o v + dist x v + dist x y ≤
      2*dist x o + dist o y + 2*dist u v + 10*D := by
  have t : Before x y u v := le_trans l r
  have f : dist o u + dist x y ≤ dist x o + dist y u + 2*D := by
    have c := R.hyp o u x y
    unfold gp at c
    rw [sub_le_iff_le_add,min_le_iff] at c
    unfold Before at l
    rcases c with e|e <;> linarith [dist_comm y x,dist_comm o x,dist_comm u x]
  have k : dist o v + dist x y ≤ dist y o + dist x v + 2*D := by
    have c := R.hyp o v x y
    unfold gp at c
    rw [sub_le_iff_le_add,min_le_iff] at c
    unfold Before at r
    rcases c with e|e <;> linarith [dist_comm y x,dist_comm o x,dist_comm v x]
  linarith [hu.four hv edge t,dist_comm o y]

theorem Balanced.cut_bound (h : R.Balanced J x o y)
    (hu : R.Mark x y u) (hv : R.Mark x y v)
    (edge : u = x ∨ v = y ∨ 2*ρ ≤ dist u v)
    (l : Before x y u o) (r : Before x y o v)
    {g k : Y.G} (hg : g ∈ J) (hk : k ∈ J) :
    dist x y ≤ dist x (k • u) + dist (k • u) (k • v) + dist (k • v) (g • y) + 7*D := by
  have a := h.base k hk
  have b := h.cost (k⁻¹*g) (J.mul_mem (J.inv_mem hk) hg)
  have t (p : Y.X) : dist p ((k⁻¹*g) • y) ≤ dist p v + dist (k • v) (g • y) := by
    rw [mul_smul]
    have e := dist_triangle p v (k⁻¹ • g • y)
    rwa [← Y.iso k v (k⁻¹ • g • y),smul_inv_smul] at e
  have e := dist_triangle x (k • u) (k • o)
  rw [Y.iso,dist_comm u o] at e
  rw [Y.iso]
  linarith [t x,t o,Before.cross_sum hu hv edge l r,R.delta]

theorem Balanced.crossing (h : R.Balanced J x o y)
    {g : Y.G} (hg : g ∈ J) {n : ℕ} {w z : ℕ → Y.X}
    (start : w 0 = x) (stop : w (n+1) = y)
    (left : z 0 = x) (right : z (n+1) = g • y)
    (path : Broken z (n+1) (12*D) D)
    (marks : ∀ i ≤ n+1, R.Mark x y (w i))
    (edges : ∀ i < n+1, 0 < i → i+1 < n+1 → 2*ρ ≤ dist (w i) (w (i+1)))
    (link : ∀ i < n+1, ∃ k ∈ J, z i = k • w i ∧ z (i+1) = k • w (i+1)) :
    dist x y ≤ dist x (g • y) + 100*D := by
  obtain ⟨i,hi,l,r⟩ := Before.cross start stop o
  obtain ⟨k,hk,s,t⟩ := link i hi
  have edge : w i = x ∨ w (i+1) = y ∨ 2*ρ ≤ dist (w i) (w (i+1)) := by
    by_cases p : i = 0
    · exact Or.inl (p.symm ▸ start)
    by_cases q : i+1 = n+1
    · exact Or.inr (Or.inl (by rw [q,stop]))
    exact Or.inr (Or.inr (edges i hi (by omega) (by omega)))
  have f := h.cut_bound (marks i hi.le) (marks _ hi) edge l r hg hk
  rw [← s,← t] at f
  have p := path.vertex (Nat.zero_le i) (Nat.le_succ i) hi
  have q := path.vertex (Nat.zero_le (i+1)) hi le_rfl
  rw [left] at p
  rw [left,right] at q
  unfold gp at p q
  linarith [dist_comm (z i) x, dist_comm (z (i+1)) x,R.delta]

end Engel.Stage.Rotors
