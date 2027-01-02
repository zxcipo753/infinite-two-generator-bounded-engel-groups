module

public import Engel.IdealEnds
public import Engel.MetricBounds
public import Engel.FiniteLimit

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {D : ℝ} {γ η : ℝ → X}

/-- Pointwise closeness to the other line, independent of the original
bound on synchronous distances. -/
theorem parallel_point (hyp : Hyperbolic X D) (hd : 0 < D)
    (l : Line γ) (m : Line η) (h : ∃ M, ∀ t, dist (γ t) (η t) ≤ M) (s : ℝ) :
    ∃ r, dist (η s) (γ r) ≤ 4*D := by
  obtain ⟨u,v,_,b⟩ := remote_product hyp hd l m s h
  obtain ⟨_,⟨r,rfl⟩,e⟩ := chord_point hyp (l.chord u v) (η s)
  exact ⟨r,by linarith⟩

theorem parallel_difference (hyp : Hyperbolic X D) (hd : 0 < D)
    (l : Line γ) (m : Line η) (h : ∃ M, ∀ t, dist (γ t) (η t) ≤ M)
    {s r a : ℝ} (hr : dist (η s) (γ r) ≤ 4*D) (ha : dist (η 0) (γ a) ≤ 4*D) :
    |r-(s+a)| ≤ 16*D := by
  obtain ⟨M,hm⟩ := h
  let t := max 0 (max s (max r a)) + M + 4*D
  obtain ⟨b,hb⟩ := parallel_point hyp hd l m ⟨M,hm⟩ t
  have bt : t-b ≤ M+4*D := by
    apply (le_abs_self _).trans
    rw [← l]
    exact (dist_triangle _ (η t) _).trans (add_le_add (hm t) hb)
  have mn : 0 ≤ M := dist_nonneg.trans (hm 0)
  have h₁ := le_max_left (0:ℝ) (max s (max r a))
  have h₂ := le_max_right (0:ℝ) (max s (max r a))
  have h₃ := le_max_left s (max r a)
  have h₄ := le_max_right s (max r a)
  have aux (u v : ℝ) (hu : u ≤ t) (hv : v ≤ b) (e : dist (η u) (γ v) ≤ 4*D) :
      |(t-u)-(b-v)| ≤ 8*D := by
    rw [← abs_of_nonneg (sub_nonneg.mpr hu),← abs_of_nonneg (sub_nonneg.mpr hv),← l b v,← m t u]
    rw [abs_le]
    constructor <;> linarith [dist_triangle (η t) (γ b) (η u),dist_triangle (γ b) (γ v) (η u),
      dist_triangle (γ b) (η t) (γ v),dist_triangle (η t) (η u) (γ v),
      dist_comm (γ b) (η t),dist_comm (γ v) (η u)]
  have et : max 0 (max s (max r a)) + M + 4*D = t := rfl
  have er := abs_le.mp (aux s r (by linarith) (by linarith [le_max_left r a]) hr)
  have ea := abs_le.mp (aux 0 a (by linarith) (by linarith [le_max_right r a]) ha)
  rw [abs_le]
  constructor <;> linarith

theorem parallel_shift (hyp : Hyperbolic X D) (hd : 0 < D)
    (l : Line γ) (m : Line η) (h : ∃ M, ∀ t, dist (γ t) (η t) ≤ M) :
    ∃ a, ∀ s, dist (η s) (γ (s+a)) ≤ 20*D := by
  obtain ⟨a,ha⟩ := parallel_point hyp hd l m h 0
  refine ⟨a,fun s => ?_⟩
  obtain ⟨r,hr⟩ := parallel_point hyp hd l m h s
  have e := parallel_difference hyp hd l m h hr ha
  rw [← l] at e
  exact (dist_triangle _ (γ r) _).trans (by linarith)

end Engel.Cone

namespace Engel.Stage
open Cone
variable {Y : Stage} {D t : ℝ} {g : Y.G} {γ : ℝ → Y.X}

theorem parallel_power (hyp : Hyperbolic Y.X D) (a : Y.AxisLine g γ) (k : ℕ) :
    ∃ M, ∀ s, dist (γ s) (g^k • γ s) ≤ M := by
  obtain ⟨M,h⟩ := axis_parallel hyp a
  refine ⟨k*M,fun s => ?_⟩
  change Y.disp (g^k) (γ s) ≤ _
  induction k with
  | zero => simp [disp]
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (Y.disp_mul _ _ _).trans (add_le_add ih (h s))

theorem line_image (l : Line γ) (g : Y.G) : Line (fun s => g • γ s) :=
  fun s t => (Y.iso _ _ _).trans (l s t)

/-- Far enough along the positive orbit, every approximate projection
lies on the positive ray. -/
theorem positive_ray (a : Y.AxisLine g γ) (hd : 0 < D) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ r, dist (g^n • γ 0) (γ r) ≤ 4*D → 0 ≤ r := by
  obtain ⟨R,N,p⟩ := a.2.1 (5*D)
  refine ⟨N,fun n hn r e => ?_⟩
  by_contra! neg
  let s := max R 0
  have hs : 0 ≤ s := le_max_right _ _
  have b := p s (le_max_left _ _) n hn
  rw [one_mul] at b
  have eq : dist (γ s) (γ r) = dist (γ 0) (γ s) + dist (γ 0) (γ r) := by
    rw [a.1,a.1,a.1,abs_of_nonneg (by linarith : 0 ≤ s-r),
      abs_of_nonpos (by linarith : 0-s ≤ 0),abs_of_nonneg (by linarith)]
    ring
  unfold gp at b
  linarith [dist_triangle (γ s) (g^n • γ 0) (γ r),dist_triangle (γ 0) (γ r) (g^n • γ 0),
    dist_comm (γ r) (g^n • γ 0)]

theorem iterate_shift {b E : ℝ} (move : ∀ s, dist (g • γ s) (γ (s+b)) ≤ E) (n : ℕ) :
    dist (g^n • γ 0) (γ (n*b)) ≤ n*E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_smul,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
    apply (dist_triangle _ (g • γ (n*b)) _).trans
    rw [Y.iso]
    exact add_le_add ih (move _)

end Engel.Stage
