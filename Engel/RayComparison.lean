module

public import Engel.BoundaryPair
public import Engel.OrbitHull

@[expose] public section

namespace Engel.Stage
open Cone
variable {Y : Stage} {D e f : ℝ} {γ η : ℝ → Y.X}

def RayMatch (Y : Stage) (γ η : ℝ → Y.X) (e f : ℝ) : Prop :=
  ∀ B : ℝ, ∃ s ≥ 0, ∃ t ≥ 0, B ≤ gp (γ (e*s)) (η (f*t)) (γ 0)

theorem RayMatch.sync (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (l : Line γ) (m : Line η) (he : |e| = 1) (hf : |f| = 1)
    (h : Y.RayMatch γ η e f) (r : ℝ) (hr : 0 ≤ r) :
    dist (γ (e*r)) (η (f*r)) ≤ 3*dist (γ 0) (η 0) + 4*D := by
  let b := dist (γ 0) (η 0)
  have hb : 0 ≤ b := dist_nonneg
  have unit (u : ℝ) (hu : 0 ≤ u) : dist (η 0) (η (f*u)) = u := by
    rw [m,zero_sub,abs_neg,abs_mul,hf,one_mul,abs_of_nonneg hu]
  have step (u : ℝ) (hu : 0 ≤ u) : dist (γ 0) (η (f*u)) ≤ b+u :=
    (dist_triangle _ (η 0) _).trans (by rw [unit u hu])
  obtain ⟨s,hs,t,ht,p⟩ := h (r+b)
  have rs := p.trans (gp_upper _ _ _)
  rw [l,zero_sub,abs_neg,abs_mul,he,one_mul,abs_of_nonneg hs] at rs
  rw [gp_comm] at p
  have rt := p.trans ((gp_upper _ _ _).trans (step _ ht))
  have a := ray_gp l he hr hs
  rw [min_eq_left (by linarith : r ≤ s)] at a
  have u := gp_link hyp a.ge (show r ≤ gp (η (f*t)) (γ (e*s)) (γ 0) by linarith)
  have v := shift_product (η 0) (γ 0) (η (f*r)) (η (f*t)) (η (f*t))
  rw [dist_self,dist_comm (η 0),ray_gp m hf hr ht,min_eq_left (by linarith : r ≤ t)] at v
  have w := gp_link hyp (show r-b-D ≤ gp (γ (e*r)) (η (f*t)) (γ 0) by linarith)
    (show r-b-D ≤ gp (η (f*r)) (η (f*t)) (γ 0) by unfold b; linarith)
  unfold gp at w
  rw [l,zero_sub,abs_neg,abs_mul,he,one_mul,abs_of_nonneg hr] at w
  change _ ≤ 3*b + 4*D
  linarith [step r hr]

theorem ray_match_iff (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (l : Line γ) (m : Line η) (he : |e| = 1) (hf : |f| = 1) :
    Y.RayMatch γ η e f ↔ ∃ M, ∀ r ≥ 0, dist (γ (e*r)) (η (f*r)) ≤ M := by
  refine ⟨fun h => ⟨_,h.sync hyp hd l m he hf⟩,?_⟩
  rintro ⟨M,h⟩ B
  let r := max 0 (2*B+M)
  have hr : 0 ≤ r := le_max_left _ _
  refine ⟨r,hr,r,hr,?_⟩
  unfold gp
  rw [l,zero_sub,abs_neg,abs_mul,he,one_mul,abs_of_nonneg hr]
  linarith [h r hr,dist_nonneg (x := γ 0) (y := η (f*r)),show 2*B+M ≤ r from le_max_right _ _]

theorem ordered_ends (hyp : Hyperbolic Y.X D) (hd : 0 < D) (l : Line γ) (m : Line η)
    (neg : Y.RayMatch γ η (-1) (-1)) (pos : Y.RayMatch γ η 1 1) :
    (∀ t, ∃ s, dist (η t) (γ s) ≤ 4*D) ∧ (∀ t, ∃ s, dist (γ t) (η s) ≤ 4*D) := by
  have close (s) : dist (γ s) (η s) ≤ 3*dist (γ 0) (η 0) + 4*D := by
    rcases le_total 0 s with hs|hs
    · simpa only [one_mul] using pos.sync hyp hd.le l m (by norm_num) (by norm_num) s hs
    simpa only [neg_one_mul,neg_neg] using
      neg.sync hyp hd.le l m (by norm_num) (by norm_num) (-s) (by linarith)
  exact ⟨parallel_point hyp hd l m ⟨_,close⟩,
    parallel_point hyp hd m l ⟨_,fun s => (dist_comm _ _).trans_le (close s)⟩⟩

/-- The product test used to define the core agrees with the
sequential limit-set condition, including both independent tails. -/
theorem approaches_iff_sequence (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (l : Line γ) (he : |e| = 1) (S : Set Y.X) :
    Y.Approaches γ e (fun _ => S) ↔
      ∃ a : ℕ → Y.X, (∀ n, a n ∈ S) ∧ Y.CommonEnd Y.base a a ∧ Y.RayEnd γ e a := by
  constructor
  · intro p
    choose t ht a ha hp using fun n : ℕ => p (n:ℝ)
    have high (i : ℕ) : (i:ℝ) ≤ t i := by
      have b := (hp i).trans (gp_upper _ _ _)
      rwa [l,zero_sub,abs_neg,abs_mul,he,one_mul,abs_of_nonneg (ht i)] at b
    have c : Y.CommonEnd (γ 0) a a := by
      intro B
      obtain ⟨N,hN⟩ := exists_nat_gt (B+2*D)
      refine ⟨N,fun i hi j hj => ?_⟩
      have u : (N:ℝ) ≤ i := Nat.cast_le.mpr hi
      have v : (N:ℝ) ≤ j := Nat.cast_le.mpr hj
      have w : (N:ℝ) ≤ gp (γ (e*t j)) (γ (e*t i)) (γ 0) := by
        rw [ray_gp l he (ht j) (ht i)]
        exact le_min (v.trans (high j)) (u.trans (high i))
      have k := gp_link hyp (show (N:ℝ) ≤ gp (a i) (γ (e*t i)) (γ 0) by
        rw [gp_comm]; exact u.trans (hp i)) w
      exact le_trans (by linarith : B ≤ N-D-D) (gp_link hyp k
        (show (N:ℝ)-D ≤ gp (a j) (γ (e*t j)) (γ 0) by rw [gp_comm]; linarith [hp j]))
    refine ⟨a,ha,c.change_base _,reaches_ray hyp hd l he c ?_⟩
    intro B
    obtain ⟨i,hi⟩ := exists_nat_gt B
    exact ⟨_,ht i,_,⟨i,hi.le,rfl⟩,hi.le.trans (hp i)⟩
  rintro ⟨a,ha,_,p⟩ B
  obtain ⟨R,N,h⟩ := p B
  exact ⟨max 0 R,le_max_left _ _,_,ha N,h _ (le_max_right _ _) N le_rfl⟩

end Engel.Stage
