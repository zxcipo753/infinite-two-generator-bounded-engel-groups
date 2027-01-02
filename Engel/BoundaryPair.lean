module

public import Engel.BoundaryChord

@[expose] public section

namespace Engel.Stage
open Cone
variable {Y : Stage} {D e : ℝ} {x : Y.X} {γ : ℝ → Y.X} {a b : ℕ → Y.X}

/-- Mixed products go to infinity independently in both indices.
A representative of an ideal endpoint satisfies this with itself. -/
def CommonEnd (Y : Stage) (x : Y.X) (a b : ℕ → Y.X) : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, B ≤ gp (a i) (b j) x

def RayEnd (Y : Stage) (γ : ℝ → Y.X) (e : ℝ) (a : ℕ → Y.X) : Prop :=
  ∀ B : ℝ, ∃ R : ℝ, ∃ N : ℕ, ∀ t ≥ R, ∀ n ≥ N, B ≤ gp (γ (e*t)) (a n) (γ 0)

theorem CommonEnd.change_base (c : Y.CommonEnd x a b) (z : Y.X) : Y.CommonEnd z a b := by
  intro B
  obtain ⟨N,h⟩ := c (B+dist x z)
  refine ⟨N,fun i hi j hj => ?_⟩
  have m := shift_product x z (a i) (b j) (b j)
  rw [dist_self] at m
  linarith [h i hi j hj]

theorem ray_gp (l : Line γ) (he : |e| = 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    gp (γ (e*s)) (γ (e*t)) (γ 0) = min s t := by
  rw [gp,l,l,l,zero_sub,zero_sub,abs_neg,abs_neg,← mul_sub,abs_mul,abs_mul,abs_mul,
    he,one_mul,one_mul,one_mul,abs_of_nonneg hs,abs_of_nonneg ht]
  rcases le_total s t with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem reaches_ray (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D) (l : Line γ) (he : |e| = 1)
    (c : Y.CommonEnd x a a)
    (near : Y.Approaches γ e (fun R => {p | ∃ n : ℕ, R ≤ n ∧ a n = p})) :
    Y.RayEnd γ e a := by
  intro B
  let R := max 0 B + 2*D
  have hr : 0 ≤ R := by unfold R; linarith [le_max_left (0:ℝ) B]
  obtain ⟨N,h⟩ := c.change_base (γ 0) R
  obtain ⟨s,hs,_,⟨i,lo,rfl⟩,g⟩ := near (max R (N:ℝ))
  have mn : N ≤ i := by exact_mod_cast (le_max_right R (N:ℝ)).trans lo
  have p : R ≤ gp (γ (e*s)) (a i) (γ 0) := (le_max_left _ _).trans g
  have rs := p.trans (gp_upper _ _ _)
  rw [l,zero_sub,abs_neg,abs_mul,he,one_mul,abs_of_nonneg hs] at rs
  refine ⟨R,N,fun t ht j hj => ?_⟩
  have u : R ≤ gp (γ (e*t)) (γ (e*s)) (γ 0) := by
    rw [ray_gp l he (hr.trans ht) hs]
    exact le_min ht rs
  have m := gp_link hyp u (show R ≤ gp (a i) (γ (e*s)) (γ 0) by rw [gp_comm]; exact p)
  have k := gp_link hyp m (show R-D ≤ gp (a j) (a i) (γ 0) by linarith [h j hj i mn])
  have : B ≤ R-D-D := by unfold R; linarith [le_max_right (0:ℝ) B]
  exact this.trans k

/-- A line joining any two distinct ideal endpoints represented
by Gromov sequences, with the given order. -/
theorem join_ends [ProperSpace Y.X] (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (ca : Y.CommonEnd x a a) (cb : Y.CommonEnd x b b) (ne : ¬ Y.CommonEnd x a b) :
    ∃ γ, Line γ ∧ Y.RayEnd γ (-1) a ∧ Y.RayEnd γ 1 b := by
  unfold CommonEnd at ne
  push Not at ne
  obtain ⟨C,cut⟩ := ne
  let U := fun R : ℝ => {p | ∃ n : ℕ, R ≤ n ∧ a n = p}
  let V := fun R : ℝ => {p | ∃ n : ℕ, R ≤ n ∧ b n = p}
  have au : Antitone U := by
    rintro _ _ le _ ⟨n,h,rfl⟩
    exact ⟨n,le.trans h,rfl⟩
  have av : Antitone V := by
    rintro _ _ le _ ⟨n,h,rfl⟩
    exact ⟨n,le.trans h,rfl⟩
  have far (R : ℝ) : ∃ u ∈ U R, ∃ v ∈ V R, R+C ≤ dist x u ∧ R+C ≤ dist x v ∧ gp u v x ≤ C := by
    obtain ⟨N,hN⟩ := exists_nat_gt R
    obtain ⟨m,hm⟩ := ca (R+C)
    obtain ⟨n,hn⟩ := cb (R+C)
    obtain ⟨i,hi,j,hj,k⟩ := cut (N+m+n)
    refine ⟨a i,⟨i,hN.le.trans (Nat.cast_le.mpr (by omega)),rfl⟩,
      b j,⟨j,hN.le.trans (Nat.cast_le.mpr (by omega)),rfl⟩,?_,?_,k.le⟩
    · simpa [gp] using hm i (by omega) i (by omega)
    simpa [gp] using hn j (by omega) j (by omega)
  obtain ⟨γ,l,_,ha,hb⟩ := boundary_chord seg hyp au av far
  exact ⟨γ,l,reaches_ray hyp hd l (by norm_num) ca ha,reaches_ray hyp hd l (by norm_num) cb hb⟩

end Engel.Stage
