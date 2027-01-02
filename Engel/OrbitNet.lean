module

public import Engel.RichPiece

@[expose] public section

namespace Engel.Stage
open Bounds
variable {Y Z : Stage} {u : ℕ} {R : ℝ}

def Net (Y : Stage) (R : ℝ) : Prop :=
  ∀ x : Y.X, ∃ g : Y.G, dist (g • x) Y.base ≤ R

theorem net_exists (geo : Geometry Y) : ∃ R, Y.Net R := by
  obtain ⟨K,hK,red⟩ := geo.cover
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall Y.base
  refine ⟨R,fun x => ?_⟩
  obtain ⟨g,m⟩ := red x
  exact ⟨g,Metric.mem_closedBall.mp (hR m)⟩

theorem Net.next (net : Y.Net R) {f : Y.G →* Z.G}
    (A : ConeAction Y Z f (invEps u) (10^35))
    (base : A.project (A.base Y.base) = Z.base) :
    Z.Net (10^35+R/2) := by
  intro z
  obtain ⟨v,rfl⟩ := A.quotient.onto z
  obtain ⟨x,hx⟩ : ∃ x, dist v (A.base x) ≤ 10^35 := by
    rcases A.radial v with ⟨x,rfl⟩|⟨w,_,x,h⟩
    · exact ⟨x,by rw [dist_self]; norm_num⟩
    exact ⟨x,by linarith [dist_nonneg (x := v) (y := w)]⟩
  obtain ⟨g,hg⟩ := net x
  refine ⟨f g,?_⟩
  rw [← A.equiv,← base]
  apply (Cone.quotient_short A.quotient _ _).trans
  apply (dist_triangle _ (g • A.base x) _).trans
  rw [A.iso,← A.action]
  have big : 2 ≤ (invEps u:ℝ) := by linarith [finite_scale u]
  have s := (mul_le_mul_of_nonneg_right big
    (dist_nonneg (x := A.base (g • x)) (y := A.base Y.base))).trans (A.short _ _)
  linarith

theorem Net.move (net : Y.Net R) (x y : Y.X) :
    ∃ g : Y.G, dist (g • x) y ≤ 2*R := by
  obtain ⟨a,ha⟩ := net x
  obtain ⟨b,hb⟩ := net y
  refine ⟨b⁻¹*a,?_⟩
  rw [mul_smul,← Y.iso b,smul_inv_smul]
  linarith [dist_triangle_right (a • x) (b • y) Y.base]

theorem Net.target (net : Y.Net R) (geo : Geometry Y) (inf : Infinite Y.G)
    (v : Y.X) (t : ℝ) (pos : 0 ≤ t) : ∃ g : Y.G, |dist v (g • v) - t| ≤ 2*R := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨b,hb⟩ : ∃ b : Y.G, t ≤ Y.disp b v := by
    by_contra! h
    exact Set.infinite_univ ((finite_movers v t).subset (fun g _ => (h g).le))
  obtain ⟨y,_,hy,_⟩ := geo.segments _ _ t pos hb
  obtain ⟨g,hg⟩ := net.move v y
  refine ⟨g,?_⟩
  rw [abs_le]
  constructor <;> linarith [dist_triangle v (g • v) y,dist_triangle v y (g • v),dist_comm (g • v) y]

theorem paired (geo : Geometry Y) (inf : Infinite Y.G) (net : Y.Net (4*10^35))
    {a : Y.G} (tors : IsOfFinOrder a) {v : Y.X} (fix : a • v = v)
    (bound : ∀ x, dist x v ≤ 10^35 + Y.disp a x / 2 + 10^20) :
    ∃ b, IsOfFinOrder b ∧ unitLength u ≤ Y.energy a b ∧ Y.energy a b ≤ 3*unitLength u := by
  have le : (10:ℝ)^80 ≤ unitLength u := by
    obtain ⟨h,t,_⟩ := pair_margins u
    linarith
  obtain ⟨g,d⟩ := net.target geo inf v (2*unitLength u) (by linarith)
  rw [abs_le] at d
  let b := g*a*g⁻¹
  have f : b • g • v = g • v := by unfold b; rw [mul_smul,inv_smul_smul,mul_smul,fix]
  refine ⟨b,NC.order_map (MulAut.conj g).toMonoidHom tors,?_,?_⟩
  · apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨v⟩)
    rintro _ ⟨x,rfl⟩
    have q := bound (g⁻¹ • x)
    unfold disp at q
    rw [← Y.iso g (g⁻¹ • x) v,← Y.iso g (g⁻¹ • x) (a • g⁻¹ • x),smul_inv_smul] at q
    have e : Y.disp b x = dist x (g • a • g⁻¹ • x) := by unfold disp b; rw [mul_smul,mul_smul]
    linarith [dist_triangle_left v (g • v) x,bound x,d.1,le_max_left (Y.disp a x) (Y.disp b x),
      le_max_right (Y.disp a x) (Y.disp b x)]
  obtain ⟨x,_,h,t⟩ := geo.segments v (g • v) (dist v (g • v)/2)
    (by positivity) (by linarith [dist_nonneg (x := v) (y := g • v)])
  apply (Y.energy_le _ _ x).trans
  exact max_le ((fixed_move x fix).trans (by linarith [d.2,dist_comm x v]))
    ((fixed_move x f).trans (by linarith [d.2]))

end Engel.Stage
