module

public import Engel.StrictSystole

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {x y : Y.X} {L D q d R : ℝ} {γ : ℝ → Y.X}

structure Ruler (Y : Stage) (γ : ℝ → Y.X) (A : ℝ) : Prop where
  metric : ∀ s t, 0 ≤ s → s ≤ A → 0 ≤ t → t ≤ A → dist (γ s) (γ t) = |s-t|

theorem make_ruler [ProperSpace Y.X] (seg : Y.Segments) (x y : Y.X) :
    ∃ γ, γ 0 = x ∧ γ (dist x y) = y ∧ Y.Ruler γ (dist x y) := by
  obtain ⟨_,f,l,r,_,lip⟩ := segment_travel seg x y Set.univ (fun _ _ => trivial)
  have e (s t) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ dist x y) :
      dist (f s) (f t) = t-s := by
    have a := lip 0 s le_rfl hs (st.trans ht)
    have b := lip t _ (hs.trans st) ht le_rfl
    rw [l] at a
    rw [r] at b
    linarith [lip s t hs st ht,dist_triangle x (f s) y,dist_triangle (f s) (f t) y]
  refine ⟨f,l,r,⟨fun s t hs ms ht mt => ?_⟩⟩
  rcases le_total s t with k|k
  · rw [e _ _ hs k mt,abs_of_nonpos (by linarith)]; ring
  rw [dist_comm,e _ _ ht k ms,abs_of_nonneg (by linarith)]

theorem Ruler.near (r : Y.Ruler γ (dist x y)) (l : γ 0 = x) (h : γ (dist x y) = y)
    (hyp : Hyperbolic Y.X D) {p : Y.X} (cap : gp x y p ≤ q) (le : dist x p ≤ dist x y) :
    dist p (γ (dist x p)) ≤ 2*q+2*D := by
  let z := γ (dist x p)
  have lo : 0 ≤ dist x p := dist_nonneg
  have xz : dist x z = dist x p := by
    have e := r.metric _ _ le_rfl dist_nonneg lo le
    rwa [l,zero_sub,abs_neg,abs_of_nonneg lo] at e
  have yz : dist y z = dist x y - dist x p := by
    have e := r.metric _ _ dist_nonneg le_rfl lo le
    rwa [h,abs_of_nonneg (sub_nonneg.mpr le)] at e
  have nn := (gp_nonneg x y p).trans cap
  unfold gp at cap
  rw [dist_comm p y,dist_comm p x] at cap
  change dist p z ≤ _
  rcases min_le_iff.mp (show min (gp p y x) (gp z y x) ≤ gp p z x + D
      from by linarith [hyp p z y x]) with a|a
  · unfold gp at a; rw [xz,dist_comm p y] at a; linarith
  unfold gp at a; rw [xz,dist_comm z y,yz] at a
  linarith

variable {n : ℕ} {v : ℕ → Y.X}

/-- The width of the end connections only enters the distance needed
to stay away from the two ends. It does not enter the coordinate error. -/
theorem row_project (br : Broken v n q D) (hd : 0 < D)
    (big : 100* (q+10*D) ≤ L) (r : Y.Ruler γ (dist x y))
    (l : γ 0 = x) (h : γ (dist x y) = y)
    (left : dist (v 0) x ≤ 6*L) (right : dist (v n) y ≤ 6*L)
    (far : 2000*L < dist x y) (i : ℕ) (hi : i ≤ n)
    (lo : 500*L ≤ dist x (v i)) (up : dist x (v i) ≤ 1500*L) :
    dist (v i) (γ (dist x (v i))) ≤ 2*q+10*D := by
  have nn := br.bound
  have a := change_ends br.hyp hd (br.vertex (Nat.zero_le i) hi le_rfl) left right
    (by linarith [dist_triangle (v i) (v 0) x,dist_comm (v i) x])
    (by linarith [dist_triangle x (v i) y,dist_triangle (v i) (v n) y])
  linarith [r.near l h br.hyp a (by linarith)]

theorem row_increment (br : Broken v n q D) (hd : 0 < D)
    (big : 100*(q+10*D) ≤ L) (left : dist (v 0) x ≤ 6*L)
    (i : ℕ) (hi : i < n) (lo : 500*L ≤ dist x (v i)) :
    dist x (v i) + dist (v i) (v (i+1)) - 2*(q+3*D) ≤ dist x (v (i+1)) := by
  have nn := br.bound
  have far : q+2*D+D < gp (v 0) x (v i) := by
    unfold gp
    linarith [dist_nonneg (x := v i) (y := v 0),dist_comm (v i) x]
  have h := gp_turn br.hyp (br.vertex (Nat.zero_le i) (Nat.le_succ i) hi) far
  unfold gp at h
  linarith [dist_comm (v i) x,dist_comm (v (i+1)) x]

end Engel.Stage
