module

public import Engel.RayComparison
public import Engel.AxialSelection

@[expose] public section

namespace Engel.Stage
open Cone
variable {Y : Stage} {D e f B : ℝ} {g h : Y.G} {γ η : ℝ → Y.X}

def SameEnds (Y : Stage) (γ η : ℝ → Y.X) : Prop :=
  ∃ f : ℝ, |f| = 1 ∧ Y.RayMatch γ η 1 f ∧ Y.RayMatch γ η (-1) (-f)

theorem near_ends (hyp : Hyperbolic Y.X D) (hd : 0 < D) (l : Line γ) (m : Line η)
    (near : ∀ t, ∃ s, dist (γ t) (η s) ≤ B) : Y.SameEnds γ η := by
  have ray (e : ℝ) (he : |e| = 1) : Y.RayMatch γ η e 1 ∨ Y.RayMatch γ η e (-1) := by
    by_contra! bad
    unfold RayMatch at bad
    push Not at bad
    obtain ⟨⟨a,ha⟩,b,hb⟩ := bad
    let t := max 0 (2*max a b+B)
    have ht : 0 ≤ t := le_max_left _ _
    have hi : 2*max a b+B ≤ t := le_max_right _ _
    obtain ⟨s,hs⟩ := near (e*t)
    have low : max a b ≤ gp (γ (e*t)) (η s) (γ 0) := by
      rw [gp,l,zero_sub,abs_neg,abs_mul,he,one_mul,abs_of_nonneg ht]
      linarith [dist_nonneg (x := γ 0) (y := η s)]
    rcases le_total 0 s with p|p
    · have u := ha t ht s p
      rw [one_mul] at u
      linarith [le_max_left a b]
    have u := hb t ht (-s) (by linarith)
    rw [neg_one_mul,neg_neg] at u
    linarith [le_max_right a b]
  have unique {u : ℝ} (hu : |u| = 1) (a : Y.RayMatch γ η 1 u)
      (b : Y.RayMatch γ η (-1) u) : False := by
    let t := 3*dist (γ 0) (η 0) + 4*D + 1
    have ht : 0 ≤ t := by unfold t; positivity
    have w := dist_triangle_right (γ (1*t)) (γ (-1*t)) (η (u*t))
    rw [l,one_mul,neg_one_mul,sub_neg_eq_add,abs_of_nonneg (by linarith)] at w
    have i := a.sync hyp hd.le l m (by norm_num) hu t ht
    have j := b.sync hyp hd.le l m (by norm_num) hu t ht
    rw [one_mul] at i
    rw [neg_one_mul] at j
    unfold t at *
    linarith
  rcases ray 1 (by norm_num) with a|a <;> rcases ray (-1) (by norm_num) with b|b
  · exact (unique (by norm_num) a b).elim
  · exact ⟨1,by norm_num,a,b⟩
  · exact ⟨-1,by norm_num,a,by rwa [neg_neg]⟩
  exact (unique (by norm_num) a b).elim

variable [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (ig : ¬ IsOfFinOrder g) (axis : Y.AxisLine g γ)

include hyp hd axis in
theorem shared_mem (other : Y.AxisLine h η) (he : |e| = 1) (hf : |f| = 1)
    (a : Y.RayMatch γ η e f) : h ∈ powerGroup g := by
  obtain ⟨t,ht,st⟩ := stable_exists (Y := Y) g
  obtain ⟨u,hu,su⟩ := stable_exists (Y := Y) h
  have bound (n : ℕ) (k : ℤ) (eq : (k:ℝ)*t = e*(n*t)) :
      Y.disp h (g^k • γ 0) ≤ u+500*D+6*dist (γ 0) (η 0) := by
    have s := axis_translation hyp hd axis st k 0
    rw [zero_add,eq] at s
    linarith [disp_base_change h (g^k • γ 0) (η (f*(n*t))),
      axis_move hyp hd other su hu (f*(n*t)),
      dist_triangle (g^k • γ 0) (γ (e*(n*t))) (η (f*(n*t))),
      a.sync hyp hd.le axis.1 other.1 he hf (n*t) (by positivity)]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · exact bounded_on_powers g h (γ 0) (B := u+500*D+6*dist (γ 0) (η 0)) fun n => by
      simpa only [zpow_natCast] using bound n n (by simp)
  have mem := bounded_on_powers g⁻¹ h (γ 0) (B := u+500*D+6*dist (γ 0) (η 0)) fun n => by
    simpa only [zpow_neg,zpow_natCast,inv_pow] using bound n (-n) (by simp)
  obtain ⟨i,j,pi,pj,hij⟩ := mem
  exact ⟨-i,-j,neg_ne_zero.mpr pi,neg_ne_zero.mpr pj,by simpa [inv_zpow] using hij⟩

include cover seg hyp hd axis ig in
theorem shared_ends (other : Y.AxisLine h η) (he : |e| = 1) (hf : |f| = 1)
    (a : Y.RayMatch γ η e f) : Y.SameEnds γ η := by
  have mem := shared_mem hyp hd axis other he hf a
  have ih : ¬ IsOfFinOrder h := by
    intro fin
    obtain ⟨n,hn,en⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    obtain ⟨R,N,p⟩ := other.2.1 1
    have v := p (max 0 R) (le_max_right _ _) (n*N) (by nlinarith)
    rw [pow_mul,en,one_pow,one_smul,gp,dist_self,dist_comm (η 0)] at v
    linarith
  have inside := powerGroup_maximal (powerGroup_cyclic cover seg hyp hd ig) ih mem (powerGroup_self g)
  exact near_ends hyp hd axis.1 other.1 (fun t => axial_tube cover seg hyp hd ih other
    (axis.in_hull inside hd.le t))

include cover seg hyp hd axis ig in
theorem ends_stabilizer (h : Y.G) : Y.SameEnds γ (fun t => h • γ t) ↔ h ∈ powerGroup g := by
  constructor
  · rintro ⟨f,hf,a,_⟩
    apply (powerGroup g).inv_mem_iff.mp
    apply powerGroup_rigidity ig (powerGroup_cyclic cover seg hyp hd ig)
    rw [inv_inv]
    exact shared_mem hyp hd axis (axis.conjugate h) (by norm_num) hf a
  intro mem
  apply near_ends hyp hd axis.1 (axis.conjugate h).1 (B := 10005*D)
  intro t
  have inside := Set.mem_image_of_mem (h⁻¹ • ·) (axis.in_hull (powerGroup_self g) hd.le t)
  rw [hull_fixed D ((powerGroup g).inv_mem mem)] at inside
  obtain ⟨s,hs⟩ := axial_tube cover seg hyp hd ig axis inside
  exact ⟨s,by rw [← Y.iso h _ _ ,smul_inv_smul] at hs; exact hs⟩

end Engel.Stage
