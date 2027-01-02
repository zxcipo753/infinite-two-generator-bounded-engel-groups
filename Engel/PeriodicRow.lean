module

public import Engel.FiniteExtension

@[expose] public section

namespace Engel.Stage
open Finset Filter Subgroup
variable {Y : Stage} {D q a b t d R : ℝ} {g z : Y.G} {k : ℕ}

/-- A developed row with k steps per period. Only its period endpoints
are prescribed by the action. Intermediate vertices need not be equivariant. -/
structure PeriodicRow (Y : Stage) (g : Y.G) (k : ℕ) (D q a b : ℝ) where
  v : ℕ → Y.X
  positive : 0 < k
  endpoint : ∀ n : ℕ, v (k*n) = g^n • v 0
  turn : ∀ i, gp (v i) (v (i+2)) (v (i+1)) ≤ q
  lengths : ∀ i, a ≤ dist (v i) (v (i+1)) ∧ dist (v i) (v (i+1)) ≤ b
  angle : 0 ≤ q
  margin : 2*q + 4*D < a

namespace PeriodicRow
variable (r : Y.PeriodicRow g k D q a b)
include r

theorem row_bounds (hd : 0 ≤ D) (hyp : Hyperbolic Y.X D) (m : ℕ) :
    m*(a-2*(q+D)) ≤ dist (r.v 0) (r.v m) ∧ dist (r.v 0) (r.v m) ≤ m*b := by
  have broken : Broken r.v m q D := ⟨hd,r.angle,hyp,fun i _ => r.turn i,
    fun i _ _ => r.margin.trans_le (r.lengths i).1⟩
  constructor
  · by_cases hm : m = 0
    · simp [hm]
    have lo := broken.distance (Nat.pos_of_ne_zero hm) le_rfl
    have bound : (∑ _i ∈ Ico 0 m, a) ≤ ∑ i ∈ Ico 0 m, dist (r.v i) (r.v (i+1)) :=
      sum_le_sum fun i _ => (r.lengths i).1
    simp only [sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,Nat.cast_zero] at lo bound
    linarith [r.angle]
  clear broken
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ]
    linarith [dist_triangle (r.v 0) (r.v m) (r.v (m+1)),(r.lengths m).2]

theorem speed (hd : 0 ≤ D) (hyp : Hyperbolic Y.X D) (st : Y.Stable g t) :
    k*(a-2*(q+D)) ≤ t ∧ t ≤ k*b := by
  have le (n : ℕ) (hn : 0 < n) :
      k*(a-2*(q+D)) ≤ Y.disp (g^n) (r.v 0)/n ∧ Y.disp (g^n) (r.v 0)/n ≤ k*b := by
    have h := r.row_bounds hd hyp (k*n)
    rw [r.endpoint,Nat.cast_mul] at h
    have hp : 0 < (n:ℝ) := by positivity
    rw [le_div_iff₀ hp,div_le_iff₀ hp,disp]
    constructor <;> linarith [h.1,h.2]
  exact ⟨ge_of_tendsto (st _) ((eventually_gt_atTop 0).mono fun n hn => (le n hn).1),
    le_of_tendsto (st _) ((eventually_gt_atTop 0).mono fun n hn => (le n hn).2)⟩

theorem travel (hd : 0 ≤ D) (hyp : Hyperbolic Y.X D) (x : Y.X) :
    k*(a-2*(q+D)) ≤ Y.disp g x := by
  obtain ⟨_,_,st⟩ := stable_exists (Y := Y) g
  exact (r.speed hd hyp st).1.trans (stable_le st x)

/-- Apply the row estimate after removing a finite kernel and
cyclically reducing the remaining translation. -/
theorem syllable_bounds (hd : 0 ≤ D) (hyp : Hyperbolic Y.X D)
    (lo : d-R ≤ a-2*(q+D)) (hi : b ≤ d+R)
    {K : Subgroup Y.G} [Finite K] {w : Y.G} (hz : z ∈ normalizer (K : Set Y.G))
    (hw : w*z⁻¹ ∈ K) (conj : IsConj z g) (st : Y.Stable w t) :
    k*(d-R) ≤ t ∧ t ≤ k*(d+R) := by
  have h := r.speed hd hyp (stable_conjugate (st.finite_factor hw hz) conj)
  exact ⟨(mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))⟩

end PeriodicRow
end Engel.Stage
