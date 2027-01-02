module

public import Engel.Straight

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {D q : ℝ} {g : Y.G} {x : Y.X}

structure StraightAt (Y : Stage) (g : Y.G) (x : Y.X) (D q : ℝ) : Prop where
  positive : 0 < D
  hyp : Hyperbolic Y.X D
  bound : 0 ≤ q
  turn : gp (g⁻¹ • x) (g • x) x ≤ q
  long : 2*q + 4*D < Y.disp g x

theorem straight_power [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (inf : ¬IsOfFinOrder g) (x : Y.X) :
    ∃ (n : ℕ) (q : ℝ), 0 < n ∧ Y.StraightAt (g^n) x D q := by
  obtain ⟨n,hn,e⟩ := gain cover seg hyp hd inf x
  refine ⟨n,_,hn,hd,hyp,gp_nonneg _ _ _,le_rfl,?_⟩
  rw [← gp_iso (g^n),smul_inv_smul,← mul_smul,← pow_add]
  unfold gp
  rw [dist_comm (g^n • x) x, pow_add,mul_smul,Y.iso]
  unfold disp at e ⊢
  rw [pow_add,mul_smul] at e
  linarith

namespace StraightAt
variable (s : Y.StraightAt g x D q)
include s

theorem chain (k : ℕ) : Broken (fun i : ℕ => g^i • x) k q D := by
  refine ⟨s.positive.le,s.bound,s.hyp,fun i _ => ?_,fun i _ _ => ?_⟩
  · have h := s.turn
    rw [← gp_iso (g^(i+1)),← mul_smul,pow_succ g i,mul_inv_cancel_right,
      ← mul_smul,← pow_succ,← pow_succ] at h
    exact h
  rw [pow_succ,mul_smul,Y.iso]
  exact s.long

theorem ends (k : ℕ) :
    gp ((g^k)⁻¹ • x) (g^k • x) x ≤ q+2*D := by
  have e := (s.chain (k+k)).vertex (Nat.zero_le k) (Nat.le_add_right k k) le_rfl
  simp only [pow_zero,one_smul,pow_add,mul_smul] at e
  rw [← gp_iso (g^k),smul_inv_smul]
  exact e

theorem signed_ends (j : ℤ) :
    gp ((g^j)⁻¹ • x) (g^j • x) x ≤ q+2*D := by
  cases j with
  | ofNat n => simpa only [Int.ofNat_eq_natCast,zpow_natCast] using s.ends n
  | negSucc n =>
    rw [zpow_negSucc,inv_inv,gp_comm]
    exact s.ends _

theorem chord_cover (k : ℕ) (w : Y.X)
    (hw : gp ((g^k)⁻¹ • x) (g^k • x) w ≤ q+4*D)
    (len : dist ((g^k)⁻¹ • x) w ≤ dist ((g^k)⁻¹ • x) (g^k • x)) :
    ∃ l : ℤ, dist (g^l • x) w ≤ Y.disp g x + 2*(q+4*D) + 2*D := by
  let a := (g^k)⁻¹ • x
  let z : ℕ → Y.X := fun i => (g^k)⁻¹ • g^i • x
  have first : z 0 = a := by simp [z,a]
  have last : z (k+k) = g^k • x := by simp only [z,pow_add,mul_smul,inv_smul_smul]
  have step (i : ℕ) : dist (z i) (z (i+1)) = Y.disp g x := by
    unfold z
    rw [Y.iso,pow_succ,mul_smul,Y.iso]
    rfl
  have cross (m : ℕ) (hm : dist a w ≤ dist a (z m)) :
      ∃ i ≤ m, |dist a (z i) - dist a w| ≤ Y.disp g x := by
    induction m with
    | zero =>
      refine ⟨0,le_rfl,?_⟩
      rw [first,dist_self] at hm ⊢
      rw [show dist a w = 0 from le_antisymm hm dist_nonneg,sub_zero,abs_zero]
      exact dist_nonneg
    | succ m ih =>
      by_cases e : dist a w ≤ dist a (z m)
      · obtain ⟨i,hi,h⟩ := ih e
        exact ⟨i,by omega,h⟩
      refine ⟨m+1,le_rfl,?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hm)]
      linarith [dist_triangle a (z m) (z (m+1)),step m]
  obtain ⟨i,hi,h⟩ := cross (k+k) (by rw [last]; exact len)
  have p : gp a (g^k • x) (z i) ≤ q+4*D := by
    rw [← first,← last]
    unfold z
    rw [gp_iso]
    linarith [(s.chain (k+k)).vertex (Nat.zero_le i) hi le_rfl,s.positive]
  refine ⟨-(k:ℤ)+i,?_⟩
  rw [zpow_add,zpow_neg,zpow_natCast,zpow_natCast,mul_smul]
  exact (near_chord s.hyp a (g^k • x) (z i) w p hw).trans (by linarith)

end StraightAt

theorem change_ends (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {x₁ x₂ y₁ y₂ w : Y.X} {b r : ℝ} (h : gp x₁ x₂ w ≤ r)
    (m₁ : dist x₁ y₁ ≤ b) (m₂ : dist x₂ y₂ ≤ b)
    (a : b + 2*r + 4*D < dist w x₁) (c : b + 2*r + 4*D < dist w x₂) :
    gp y₁ y₂ w ≤ r+2*D := by
  have e : r+D < gp x₁ y₁ w := by
    unfold gp
    linarith [dist_nonneg (x := w) (y := y₁)]
  have f : r+D+D < gp x₂ y₂ w := by
    unfold gp
    linarith [dist_nonneg (x := w) (y := y₂)]
  linarith [gp_turn hyp (gp_turn hyp h e) f]

end Engel.Stage
