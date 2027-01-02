module

public import Engel.ChordLimit

@[expose] public section

namespace Engel.Stage
open Cone
variable {Y : Stage} {D q : ℝ} {x : Y.X} {g : Y.G}

theorem StraightAt.reverse (a : Y.StraightAt g x D q) :
    Y.StraightAt g⁻¹ x D q :=
  ⟨a.positive,a.hyp,a.bound,by rw [inv_inv,gp_comm]; exact a.turn,by rw [Y.disp_inv]; exact a.long⟩

theorem StraightAt.aligned_powers (a : Y.StraightAt g x D q) (n m : ℕ) :
    min (Y.disp (g^n) x) (Y.disp (g^m) x) - (q+2*D) ≤ gp (g^n • x) (g^m • x) x := by
  have e (i j : ℕ) (h : i ≤ j) : Y.disp (g^i) x - (q+2*D) ≤ gp (g^i • x) (g^j • x) x := by
    have u := (a.chain j).vertex (Nat.zero_le i) h le_rfl
    rw [pow_zero,one_smul] at u
    unfold gp at u ⊢
    unfold disp
    linarith [dist_comm x (g^i • x)]
  rcases le_total n m with h|h
  · linarith [e n m h,min_le_left (Y.disp (g^n) x) (Y.disp (g^m) x)]
  rw [gp_comm]
  linarith [e m n h,min_le_right (Y.disp (g^n) x) (Y.disp (g^m) x)]

theorem StraightAt.chord_family (a : Y.StraightAt g x D q) (seg : Y.Segments)
    (far : ∀ R : ℝ, ∃ n : ℕ, R ≤ Y.disp (g^n) x) (S : Finset ℝ) :
    ∃ z : ℝ → Y.X, (∀ t ∈ S, dist (z t) x ≤ |t| + q + 4*D) ∧
      (∀ s ∈ S, ∀ t ∈ S, dist (z s) (z t) = |s-t|) ∧
      (∀ s ≥ 0, 1*s ∈ S → ∀ m : ℕ,
        min s (Y.disp (g^m) x) - (q+2*D) - D ≤ gp (z (1*s)) (g^m • x) x) ∧
      (∀ s ≥ 0, -1*s ∈ S → ∀ m : ℕ,
        min s (Y.disp (g⁻¹^m) x) - (q+2*D) - D ≤ gp (z (-1*s)) (g⁻¹^m • x) x) := by
  classical
  let T := insert 0 S
  have h0 : (0:ℝ) ∈ T := Finset.mem_insert_self _ _
  obtain ⟨w,_,hw⟩ := T.exists_max_image (fun t => |t|) ⟨0,h0⟩
  obtain ⟨n,hn⟩ := far (|w|+q+2*D)
  let u := (g^n)⁻¹ • x
  let v := g^n • x
  let r := dist u v/2
  have eq : dist x u = Y.disp (g^n) x := Y.disp_inv _ _
  have en := a.ends n
  change gp u v x ≤ _ at en
  have close : Y.disp (g^n) x ≤ r + q + 2*D := by
    unfold gp at en
    rw [eq] at en
    change (Y.disp (g^n) x + Y.disp (g^n) x - _) / 2 ≤ _ at en
    unfold r; linarith
  have hi : r ≤ Y.disp (g^n) x := by
    have j := dist_triangle u x v
    rw [dist_comm u x,eq] at j
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by
      change dist u v ≤ dist x v * 2
      change dist u v ≤ dist x v + dist x v at j
      linarith)
  have lim (s : ℝ) (hs : s ∈ T) : |s| ≤ r := by linarith [hw s hs]
  obtain ⟨z,ends,metric⟩ := sample_chord seg T (-r) r u v (by unfold r; ring)
    (fun s hs => abs_le.mp (lim s hs))
  have mid : dist (z 0) x ≤ q+4*D := by
    have i := a.hyp u v x (z 0)
    obtain ⟨l,h⟩ := ends 0 h0
    rw [dist_comm u (z 0)] at l
    have uv : dist u v = 2*r := by unfold r; ring
    have xv : dist x v = Y.disp (g^n) x := rfl
    rcases le_total (gp u x (z 0)) (gp v x (z 0)) with he|he
    · rw [min_eq_left he] at i
      unfold gp at i
      linarith [dist_comm u x]
    rw [min_eq_right he] at i
    unfold gp at i
    linarith [dist_comm v x]
  have sub : S ⊆ T := Finset.subset_insert _ _
  have c := show 0 ≤ q+2*D by linarith [a.bound,a.positive]
  refine ⟨z,?_,fun s hs t ht => metric s (sub hs) t (sub ht),?_,?_⟩
  · intro t ht
    apply (dist_triangle _ (z 0) _).trans
    rw [metric t (sub ht) 0 h0,sub_zero]
    linarith
  · intro s _ hs m
    rw [one_mul] at hs ⊢
    apply chord_direction a.hyp c (u := v) (R := Y.disp (g^n) x)
      ((le_abs_self _).trans ((lim s (sub hs)).trans hi)) _ _ rfl
    · linarith [(ends s (sub hs)).2]
    exact a.aligned_powers n m
  intro s _ hs m
  rw [neg_one_mul] at hs ⊢
  have j := lim (-s) (sub hs)
  rw [abs_neg] at j
  apply chord_direction a.hyp c (u := u) (R := Y.disp (g^n) x)
    ((le_abs_self _).trans (j.trans hi)) _ _ eq
  · rw [dist_comm]; linarith [(ends (-s) (sub hs)).1]
  have h := a.reverse.aligned_powers n m
  rw [inv_pow g n,Y.disp_inv] at h
  exact h

end Engel.Stage
