module

public import Engel.IntervalExchange

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {ρ R d u h o : ℝ}

theorem interior_odd (o u : ℝ) (hp : 0 < h) :
    ∃ j : ℤ, j % 2 = 1 ∧ u-6*h ≤ o+j*h ∧ o+j*h ≤ u-4*h := by
  let k := ⌊(u-o-5*h)/(2*h)⌋
  have a := (le_div_iff₀ (by positivity : 0 < 2*h)).mp
    (show (k:ℝ) ≤ (u-o-5*h)/(2*h) from Int.floor_le _)
  have b := (div_lt_iff₀ (by positivity : 0 < 2*h)).mp
    (show (u-o-5*h)/(2*h) < (k:ℝ)+1 from Int.lt_floor_add_one _)
  refine ⟨2*k+1,by omega,?_⟩
  push_cast
  constructor <;> linarith

/-- Equation (20) from the local turn and cell identifications in a
common geodesic coordinate. Only endpoints of subintervals are used. -/
theorem grid_distance (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ)
    (hp : 0 < R) (small : ρ ≤ R) (wide : 1000*R < h) (room : 20*h < d)
    (γ : ℝ → Y.X)
    (geod : ∀ x, u-d+1000*R ≤ x → x ≤ u-1000*R →
      dist (γ (x + -(1000*R))) (γ (x + 1000*R)) = 2000*R)
    (turn : ∃ g : Y.G, ∀ t, u-d ≤ t → t ≤ u → dist (g • γ t) (γ (2*u-t)) ≤ 3*R)
    (oddTurn : ∀ j : ℤ, j % 2 = 1 → u-d+1000*R ≤ o+j*h → o+j*h+2*h ≤ u-1000*R →
      Y.Fits (Y.ends γ (o+j*h) (1000*R))
        (fun i => Y.ends γ (o+j*h+2*h) (1000*R) (!i)) (3*R))
    (cell : ∀ x, u+1000*R ≤ x → x+2*h ≤ u+d-1000*R →
      (∀ k : ℤ, 1000*R < |x-(o+k*h)|) →
      Y.Fits (Y.ends γ x (1000*R)) (Y.ends γ (x+2*h) (1000*R)) (3*R)) :
    ∃ k : ℤ, |2*(u-o)-k*h| ≤ 10^4*R := by
  obtain ⟨j,hj,a,b⟩ := interior_odd o u (show 0 < h by linarith)
  let x := o+j*h
  change u-6*h ≤ x at a
  change x ≤ u-4*h at b
  have l : u-d+1000*R ≤ x := by linarith
  have r : x+2*h ≤ u-1000*R := by linarith
  have i := grid_reflection (w := 1000*R) (by linarith) l (by linarith) turn
  have k := grid_reflection (w := 1000*R) (by linarith) (by linarith) r turn
  by_contra! miss
  have interior (n : ℤ) : 1000*R < |2*u-(x+2*h)-(o+n*h)| := by
    have e : 2*u-(x+2*h)-(o+n*h) = 2*(u-o)-((j+2+n : ℤ):ℝ)*h := by
      unfold x
      push_cast
      ring
    rw [e]
    exact lt_trans (by linarith) (miss _)
  have m := cell _ (by linarith) (by linarith) interior
  rw [show 2*u-(x+2*h)+2*h = 2*u-x by ring] at m
  have e := reflected_conflict sq i k m.symm (oddTurn j hj l r)
  have eq : dist (Y.ends γ x (1000*R) false) (Y.ends γ x (1000*R) true) = 2000*R :=
    geod _ l (by linarith)
  linarith

/-- Two consecutive applications of (20) leave an integer multiplier
in the range required by the spacing comparison. -/
theorem grid_multiplier {x y L : ℝ} (hp : 0 < R) (large : 2*10^9*R < L)
    (a : 0.99*L ≤ x) (c : 0.99*L ≤ y) (d : y ≤ 3.01*L)
    (first : ∃ k : ℤ, |2*(u-o)-k*(x/64)| ≤ 10^4*R)
    (next : ∃ k : ℤ, |2*(u+y-o)-k*(x/64)| ≤ 10^4*R) :
    ∃ i : ℕ, i ≤ 500 ∧ |128*y-i*x| ≤ 2*10^6*R := by
  obtain ⟨j,hj⟩ := first
  obtain ⟨k,hk⟩ := next
  have lo : (0:ℝ) < x := by linarith
  obtain ⟨v,w⟩ := abs_le.mp hj
  obtain ⟨v',w'⟩ := abs_le.mp hk
  have bot : j ≤ k := by
    by_contra! lt
    have h : (k:ℝ) < j := by exact_mod_cast lt
    linarith [mul_lt_mul_of_pos_right h lo]
  have top : k-j ≤ 500 := by
    by_contra! lt
    have h : (500:ℝ) < (k:ℝ)-j := by exact_mod_cast lt
    linarith [mul_lt_mul_of_pos_right h lo]
  refine ⟨(k-j).toNat,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr bot),Int.cast_sub]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Engel.Stage
