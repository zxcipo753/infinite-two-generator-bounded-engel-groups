module

public import Engel.HullPacking

@[expose] public section

namespace Engel.Cone.Tree
open Metric
variable {I X : Type} [MetricSpace X] {D e : ℝ} {U V : Set X} {x y : X}

theorem trim (hd : 0 < D) (small : D ≤ e) (hyp : Hyperbolic X D)
    (h : Strong D U) (a : infDist x U ≤ 4*e) (b : infDist y U ≤ 4*e)
    {p : X} (line : dist x p + dist p y = dist x y)
    (lo : 8*e ≤ dist x p) (hi : 8*e ≤ dist p y) : infDist p U ≤ 5*D := by
  have side {z : X} (near : infDist z U ≤ 4*e) (far : 8*e ≤ dist z p) :
      ∃ q ∈ U, 2*D < gp z q p := by
    obtain ⟨q,hq,d⟩ := (infDist_lt_iff h.nonempty).mp (show infDist z U < 5*e by linarith)
    exact ⟨q,hq,by unfold gp; linarith [dist_triangle p q z,dist_comm z q,dist_comm z p]⟩
  obtain ⟨u,hu,l⟩ := side a lo
  obtain ⟨v,hv,r⟩ := side b (by rwa [dist_comm])
  have zero : gp x y p ≤ 0 := by unfold gp; rw [dist_comm p x]; linarith
  have f := gp_turn hyp zero (show 0+D < gp x u p by linarith)
  linarith [gp_turn hyp f (show 0+D+D < gp y v p by linarith),h.qc u hu v hv p]

theorem thick_bound {bnd : ℝ} (nn : 0 ≤ bnd) (hd : 0 < D) (small : D ≤ e) (hyp : Hyperbolic X D) (seg : Segments X)
    (hu : Strong D U) (hv : Strong D V)
    (diam : ∀ p q : X, infDist p U ≤ 5*D → infDist p V ≤ 5*D →
      infDist q U ≤ 5*D → infDist q V ≤ 5*D → dist p q ≤ bnd)
    (a : infDist x U ≤ 4*e) (b : infDist y U ≤ 4*e)
    (c : infDist x V ≤ 4*e) (d : infDist y V ≤ 4*e) : dist x y ≤ bnd + 16*e := by
  by_contra! h
  obtain ⟨p,hp,l,r⟩ := seg x y (8*e) (by linarith) (by linarith)
  obtain ⟨q,hq,s,t⟩ := seg x y (dist x y-8*e) (by linarith) (by linarith)
  have k := diam p q (trim hd small hyp hu a b hp l.ge (by linarith))
    (trim hd small hyp hv c d hp l.ge (by linarith))
    (trim hd small hyp hu a b hq (by linarith) (by linarith))
    (trim hd small hyp hv c d hq (by linarith) (by linarith))
  linarith [dist_triangle x p q]

end Engel.Cone.Tree
