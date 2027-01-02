module

public import Engel.ConstructQuotient

@[expose] public section

namespace Engel.Stage
variable {Y : Stage}

/-- Finiteness of the movers of one point suffices for proper discontinuity. -/
theorem proper_action_of_moves (o : Y.X)
    (fin : ∀ R, {a : Y.G | Y.disp a o ≤ R}.Finite) :
    ProperlyDiscontinuousSMul Y.G Y.X := by
  constructor
  intro K T hK hT
  obtain ⟨a,ha⟩ := hK.isBounded.subset_closedBall o
  obtain ⟨b,hb⟩ := hT.isBounded.subset_closedBall o
  apply (fin (a+b)).subset
  rintro g ⟨_,⟨x,hx,rfl⟩,hy⟩
  change dist o (g • o) ≤ _
  linarith [Metric.mem_closedBall.mp (ha hx), Metric.mem_closedBall.mp (hb hy),
    dist_triangle o (g • x) (g • o), Y.iso g x o, dist_comm o (g • x)]

theorem proper_space_of_moves (o : Y.X)
    (fin : ∀ R, {a : Y.G | Y.disp a o ≤ R}.Finite) (cover : Y.CompactCover) :
    ProperSpace Y.X := by
  obtain ⟨K,hK,cov⟩ := cover
  obtain ⟨b,hb⟩ := hK.isBounded.subset_closedBall o
  constructor
  intro x r
  let F := {a : Y.G | Y.disp a o ≤ dist o x + r + b}
  have comp : IsCompact (⋃ g ∈ F, (g⁻¹ • ·) '' K) := by
    apply (fin _).isCompact_biUnion
    intro g _
    exact hK.image (Isometry.continuous (Isometry.of_dist_eq (Y.iso g⁻¹)))
  apply comp.of_isClosed_subset Metric.isClosed_closedBall
  intro z hz
  obtain ⟨g,hg⟩ := cov z
  have mem : g ∈ F := by
    have d := dist_triangle o (g • z) (g • o)
    rw [Y.iso,dist_comm o (g • z)] at d
    change dist o (g • o) ≤ _
    linarith [Metric.mem_closedBall.mp (hb hg),Metric.mem_closedBall.mp hz,
      dist_triangle z x o,dist_comm o x]
  exact Set.mem_biUnion mem ⟨_,hg,inv_smul_smul g z⟩

end Engel.Stage

namespace Engel.Cone
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    {D ρ : ℝ} {S : Set (Piece X D)} {N : Subgroup G}

/-- A long cone crossing can be shortened in the base by changing
the lift by an element of the filling kernel. Small steps cost at
most three times their length by the cone formula. -/
theorem Chain.shift (hr : 1 ≤ ρ) (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)
    {B : ℝ} (hb : 3 ≤ B)
    (shift : ∀ W : S, ∀ x ∈ W.val.carrier, ∀ y ∈ W.val.carrier,
      ∃ k ∈ N, dist x (k • y) ≤ B/10)
    {x y : X} {a : ℝ} (walk : Chain S ρ x y a) :
    ∃ k ∈ N, dist x (k • y) ≤ B*a := by
  induction walk with
  | start => exact ⟨1,N.one_mem,by simp⟩
  | @base a z _ y ih =>
    obtain ⟨k,hk,t⟩ := ih
    refine ⟨k,hk,?_⟩
    have d := dist_triangle x (k • z) (k • y)
    rw [iso] at d
    nlinarith [show 0 ≤ dist z y from dist_nonneg]
  | @cone a z y _ W hw hz hy ih =>
    obtain ⟨k,hk,t⟩ := ih
    have u := dist_nonneg.trans (W.lower _ hz _ hy)
    have v := cost_nonneg hr u
    obtain ⟨l,hl,e⟩ : ∃ l ∈ N, dist z (l • y) ≤ B*cost ρ (W.length z y) := by
      by_cases tiny : cost ρ (W.length z y) ≤ 1/10
      · refine ⟨1,N.one_mem,?_⟩
        rw [one_smul]
        exact (W.lower _ hz _ hy).trans ((cheap hr u tiny).trans
          (mul_le_mul_of_nonneg_right hb v))
      obtain ⟨l,hl,d⟩ := shift ⟨W,hw⟩ z hz y hy
      exact ⟨l,hl,d.trans (by nlinarith)⟩
    refine ⟨k*l,N.mul_mem hk hl,?_⟩
    rw [mul_smul,mul_add]
    exact (dist_triangle x (k • z) _).trans (add_le_add t ((iso _ _ _).trans_le e))

end Engel.Cone

namespace Engel.ConeAction
open Cone
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

/-- Every bounded move downstairs has a representative of bounded
displacement on the original base. No properness downstairs is used. -/
theorem finite_base_moves [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    {X : Type} [MetricSpace X] [MulAction Y.G X] {D : ℝ}
    (hr : 1 ≤ ρ) (hl : 0 < L)
    (iso : ∀ (g : Y.G) (x y : X), dist (g • x) (g • y) = dist x y)
    (φ : Y.X → X) (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (base : ∀ x y, dist (A.base x) (A.base y) = baseDistance ρ D F h (φ x) (φ y))
    {B : ℝ} (hb : 3 ≤ B)
    (shift : ∀ W : pieces D F h, ∀ x ∈ W.val.carrier, ∀ y ∈ W.val.carrier,
      ∃ k ∈ f.ker, dist x (k • y) ≤ B/10)
    (o : Y.X) (R : ℝ) : {g : Z.G | Z.disp g (A.project (A.base o)) ≤ R}.Finite := by
  apply ((Stage.finite_movers o (L*(B*(R+1)))).image f).subset
  intro g hg
  obtain ⟨a,rfl⟩ := A.epi g
  change dist (A.project (A.base o)) (f a • A.project (A.base o)) ≤ R at hg
  rw [← A.equiv,← A.action] at hg
  have cut : ¬ ∀ j : f.ker, R+1 ≤ dist (A.base o) (j • A.base (a • o)) :=
    mt (A.quotient.lower _ _ _).mpr (by linarith)
  push Not at cut
  obtain ⟨j,hj⟩ := cut
  change dist _ (j.val • A.base (a • o)) < _ at hj
  rw [← A.action,base,baseDistance,glued_base hr (pieces_laws h)] at hj
  obtain ⟨b,walk,lt⟩ := exists_lt_of_csInf_lt ⟨_,Chain.base .start _⟩ hj
  obtain ⟨k,hk,d⟩ := Chain.shift hr iso hb shift walk
  refine ⟨k*(j.val*a),?_,by rw [map_mul,map_mul,show f k = 1 from hk,
    show f j.val = 1 from j.property,one_mul,one_mul]⟩
  change dist o _ ≤ _
  rw [mul_smul,mul_smul,scale,equiv k]
  exact mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_left lt.le (by linarith))) hl.le

end Engel.ConeAction
