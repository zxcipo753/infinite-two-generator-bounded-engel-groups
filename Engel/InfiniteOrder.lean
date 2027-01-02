module

public import Engel.TranslationLength

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {D : ℝ}

theorem torsion_turn (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a : Y.G} (ha : IsOfFinOrder a) (x : Y.X) :
    Y.disp a x ≤ 2 * gp (a⁻¹ • x) (a • x) x + 4*D := by
  by_contra! big
  linarith [orbit_bound hyp hd (stable_zero ha) x (gp_nonneg _ _ _) le_rfl big]

theorem opposite_moves (hyp : Hyperbolic Y.X D) (hd : 0 < D) {a b : Y.G}
    (x : Y.X) (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (la : 2*gp (a • x) (b • x) x + 20*D < Y.disp a x)
    (lb : 2*gp (a • x) (b • x) x + 20*D < Y.disp b x) :
    ¬ IsOfFinOrder (a⁻¹*b) := by
  let r := gp (a • x) (b • x) x
  have t : r+D < gp (a • x) (a⁻¹ • x) x := by
    rw [gp_comm]; unfold r; linarith [torsion_turn hyp hd ha x]
  have u : r+D+D < gp (b • x) (b⁻¹ • x) x := by
    rw [gp_comm]; unfold r; linarith [torsion_turn hyp hd hb x]
  have p := gp_turn hyp (gp_turn hyp (le_refl r) t) u
  have e : r+D+D+D < gp (a⁻¹ • x) (a⁻¹ • b • x) x := by
    rw [← gp_iso a,smul_inv_smul,smul_inv_smul,gp_comm]
    unfold r
    have z := gp_side (b • x) x (a • x)
    rw [gp_comm (b • x) (a • x)] at z
    unfold disp at la
    linarith
  have f : r+D+D+D+D < gp (b⁻¹ • x) (b⁻¹ • a • x) x := by
    rw [← gp_iso b,smul_inv_smul,smul_inv_smul,gp_comm]
    unfold r
    have z := gp_side (a • x) x (b • x)
    unfold disp at lb
    linarith
  have w := gp_turn hyp (gp_turn hyp p e) f
  intro fin
  have k := torsion_turn hyp hd fin x
  rw [mul_inv_rev,inv_inv,mul_smul,mul_smul,gp_comm] at k
  unfold disp at k la lb
  rw [mul_smul,← Y.iso a x (a⁻¹ • b • x),smul_inv_smul] at k
  unfold r gp at *
  linarith

/-- An infinite group with this action cannot consist of torsion.
Choose opposite orbit points relative to a midpoint. If both moves
are torsion, their difference has a broken orbit. -/
theorem infinite_order [Infinite Y.G] [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D) :
    ∃ g : Y.G, ¬ IsOfFinOrder g := by
  by_contra! tors
  obtain ⟨K,hK,h⟩ := cover
  let o := Y.base
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨b,hb⟩ := h o
  have nn : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hb))
  obtain ⟨g,hg⟩ : ∃ g, 10*R + 100*D < Y.disp g o := by
    by_contra! e
    have fin := finite_movers o (10*R+100*D)
    have eq : {g : Y.G | Y.disp g o ≤ 10*R + 100*D} = Set.univ := Set.eq_univ_of_forall e
    rw [eq] at fin
    exact Set.infinite_univ fin
  let y := g • o
  change 10*R + 100*D < dist o y at hg
  obtain ⟨z,_,a,c⟩ := seg o y (dist o y/2) (by linarith) (by linarith)
  obtain ⟨u,hu⟩ := h z
  have he : dist (u • z) o ≤ R := Metric.mem_closedBall.mp (hR hu)
  have hf : dist ((g*u) • z) y ≤ R := by unfold y; rw [mul_smul,Y.iso]; exact he
  have left : dist z (u • z) ≤ dist o y/2 + R := by
    linarith [dist_triangle z o (u • z),dist_comm z o,dist_comm o (u • z)]
  have right : dist z ((g*u) • z) ≤ dist o y/2 + R := by
    linarith [dist_triangle z y ((g*u) • z),dist_comm y ((g*u) • z)]
  have sep : dist o y - 2*R ≤ dist (u • z) ((g*u) • z) := by
    linarith [dist_triangle o (u • z) y,dist_triangle (u • z) ((g*u) • z) y,dist_comm o (u • z)]
  apply opposite_moves hyp hd z (tors u) (tors (g*u)) _ _ (tors _)
  · unfold gp disp
    linarith
  unfold gp disp
  linarith

end Engel.Stage
