module

public import Engel.BoundaryChord

@[expose] public section

namespace Engel.Stage
open Cone Metric
variable {Y : Stage} {D : ℝ} {x y : Y.X} {S : Set Y.X} {γ : ℝ → Y.X}

/-- A ray end lies in the limit set if it has arbitrarily large
mixed products with the set. -/
def LineCore (Y : Stage) (S : Set Y.X) : Set Y.X :=
  {x | ∃ γ, Line γ ∧ Y.Approaches γ (-1) (fun _ => S) ∧
    Y.Approaches γ 1 (fun _ => S) ∧ x ∈ Set.range γ}

theorem away_from_core (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D) (hx : x ∈ Y.LineCore S)
    (z : Y.X) (R : ℝ) : ∃ a ∈ S, R ≤ dist z a ∧ dist z x - 3*D ≤ gp x a z := by
  obtain ⟨γ,l,neg,pos,s,rfl⟩ := hx
  let x := γ s
  let B := |s| + |R| + dist z x + 4*D + 1
  have big : |s| + 3*D < B := by
    unfold B; linarith [abs_nonneg R,dist_nonneg (x := z) (y := x)]
  obtain ⟨t,ht,u,hu,a⟩ := neg B
  obtain ⟨r,hr,v,hv,b⟩ := pos B
  rw [neg_one_mul] at a
  rw [one_mul] at b
  have far (w : Y.X) (m : B ≤ dist (γ 0) w) : R ≤ dist z w := by
    have e : dist (γ 0) x = |s| := by unfold x; rw [l,zero_sub,abs_neg]
    unfold B at m
    linarith [dist_triangle (γ 0) x w,dist_triangle x z w,dist_comm x z,le_abs_self R]
  have left : -t ≤ s := by
    have m := a.trans (gp_upper _ _ _)
    rw [l,zero_sub,abs_neg,abs_neg,abs_of_nonneg ht] at m
    linarith [neg_le_abs s]
  have right : s ≤ r := by
    have m := b.trans (gp_upper _ _ _)
    rw [l,zero_sub,abs_neg,abs_of_nonneg hr] at m
    linarith [le_abs_self s]
  have depth (p w : Y.X) (h : B ≤ gp p w (γ 0)) : 3*D < gp p w (γ s) := by
    have m := shift_product (γ 0) (γ s) p w w
    rw [l,zero_sub,abs_neg,dist_self] at m
    linarith
  have zero : gp (γ (-t)) (γ r) (γ s) = 0 := by
    rw [gp,l,l,l,abs_of_nonneg (sub_nonneg.mpr left),abs_of_nonpos (sub_nonpos.mpr right),
      abs_of_nonpos (sub_nonpos.mpr (left.trans right))]
    ring
  have k := gp_turn hyp zero.le (by linarith [depth _ _ a] : 0+D < gp (γ (-t)) u (γ s))
  have low := gp_turn hyp k (by linarith [depth _ _ b] : 0+D+D < gp (γ r) v (γ s))
  have h := hyp u v z (γ s)
  rcases min_le_iff.mp (show min (gp u z (γ s)) (gp v z (γ s)) ≤ 3*D by linarith) with i|i
  · rw [gp_comm] at a
    refine ⟨u,hu,far u (a.trans (gp_upper _ _ _)),?_⟩
    linarith [gp_side u z (γ s),gp_comm (γ s) u z]
  rw [gp_comm] at b
  refine ⟨v,hv,far v (b.trans (gp_upper _ _ _)),?_⟩
  linarith [gp_side v z (γ s),gp_comm (γ s) v z]

/-- The union of the lines joining limit points of any set is
5D-quasiconvex. The endpoints for the comparison line are chosen
independently on the two original lines. -/
theorem core_qc [ProperSpace Y.X] (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (hx : x ∈ Y.LineCore S) (hy : y ∈ Y.LineCore S) (z : Y.X) :
    infDist z (Y.LineCore S) ≤ gp x y z + 5*D := by
  by_contra! bad
  have dx := bad.trans_le (infDist_le_dist_of_mem hx)
  have dy := bad.trans_le (infDist_le_dist_of_mem hy)
  let C := gp x y z + 2*D
  have far (R : ℝ) : ∃ u ∈ S, ∃ v ∈ S, R+C ≤ dist z u ∧ R+C ≤ dist z v ∧ gp u v z ≤ C := by
    obtain ⟨u,hu,a,i⟩ := away_from_core hyp hd hx z (R+C)
    obtain ⟨v,hv,b,j⟩ := away_from_core hyp hd hy z (R+C)
    have m := gp_turn hyp (le_refl (gp x y z)) (by linarith : gp x y z+D < gp x u z)
    have h := gp_turn hyp m (by linarith : gp x y z+D+D < gp y v z)
    exact ⟨u,hu,v,hv,a,b,by unfold C; linarith⟩
  obtain ⟨γ,l,e,u,v⟩ := boundary_chord (U := fun _ => S) (V := fun _ => S)
    seg hyp (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) far
  have i : γ 0 ∈ Y.LineCore S := ⟨γ,l,u,v,0,rfl⟩
  unfold C at e
  linarith [infDist_le_dist_of_mem (x := z) i,dist_comm z (γ 0)]

theorem closure_qc {X : Type} [MetricSpace X] {T : Set X} {α : ℝ}
    (h : ∀ a ∈ T, ∀ b ∈ T, ∀ z, infDist z T ≤ gp a b z + α)
    (a : X) (ha : a ∈ closure T) (b : X) (hb : b ∈ closure T) (z : X) :
    infDist z (closure T) ≤ gp a b z + α := by
  rw [infDist_closure]
  have closed (u : X) : IsClosed {v | infDist z T ≤ gp u v z + α} := by
    apply isClosed_le continuous_const
    unfold gp
    exact (((continuous_const.add (continuous_const.dist continuous_id)).sub
      (continuous_const.dist continuous_id)).div_const _).add continuous_const
  rw [gp_comm]
  apply closure_minimal (s := T) _ (closed b) ha
  intro u hu
  change infDist z T ≤ gp b u z + α
  rw [gp_comm]
  exact closure_minimal (s := T) (fun v hv => h u hu v hv z) (closed u) hb

def thickHull (Y : Stage) (S : Set Y.X) (D : ℝ) := collar (Y.LineCore S) (10000*D)

theorem thick_strong [ProperSpace Y.X] (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D)
    (ne : (Y.LineCore S).Nonempty) : Strong D (Y.thickHull S D) := by
  have qc : ∀ a ∈ Y.LineCore S, ∀ b ∈ Y.LineCore S, ∀ z,
      infDist z (Y.LineCore S) ≤ gp a b z + 5*D := fun _ ha _ hb => core_qc seg hyp hd ha hb
  have eq : Y.thickHull S D = collar (closure (Y.LineCore S)) (10000*D) := by
    ext t
    simp only [thickHull,collar,Set.mem_ofPred_eq,infDist_closure]
  rw [eq]
  exact strong_collar seg hyp hd ne.closure isClosed_closure (closure_qc qc)
    (by linarith) (by linarith)

end Engel.Stage
