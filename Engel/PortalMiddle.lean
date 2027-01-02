module

public import Engel.PortalOverlap

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

theorem halfway (e : 1 ≤ dist (A.foot i p) (A.foot i q)) :
    ∃ z, gp (A.sh p) (A.sh q) z ≤ 0.001 ∧ A.Near i z (3*D) ∧
      0.5 ≤ dist z (A.foot i p) ∧ 0.5 ≤ dist z (A.foot i q) := by
  let a := A.foot i p
  let b := A.foot i q
  change 1 ≤ dist a b at e
  obtain ⟨z,h,l,r⟩ := A.seg a b (dist a b/2) (by linarith) (by linarith)
  have v : gp a b z ≤ 0 := by
    rw [gp,dist_comm z a]; linarith
  obtain ⟨w,hw,d⟩ := A.qc i a (A.mem _ _) b (A.mem _ _) z
  have u : A.Near i z (3*D) := ⟨w,hw,by linarith⟩
  have c : 0.4 ≤ gp (A.sh p) a z := by
    have k := A.foot_product p u
    change dist z a - _ - _ ≤ _ at k
    change 0.4 ≤ gp (A.sh p) (A.foot i p) z
    linarith [dist_comm z a,A.tiny.2]
  have f : 0.4 ≤ gp (A.sh q) b z := by
    unfold b at *
    linarith [A.foot_product q u,A.tiny.2]
  rw [gp_comm] at c f
  have m := gp_turn A.hyp v (by linarith [A.tiny.2] : 0+D < gp a (A.sh p) z)
  exact ⟨z,(gp_turn A.hyp m (by linarith [A.tiny.2] : 0+D+D < gp b (A.sh q) z)).trans
    (by linarith [A.tiny.2]),u,(show 0.5 ≤ dist z a by linarith [dist_comm z a]),
    (show 0.5 ≤ dist z b by linarith)⟩

theorem apart (a : A.sh p ∈ A.C i) (b : A.sh q ∈ A.C i)
    (e : 1 ≤ dist (A.foot j p) (A.foot j q)) : i = j := by
  obtain ⟨z,g,h,l,r⟩ := A.halfway e
  obtain ⟨w,hw,t⟩ := A.qc i _ a _ b z
  have near : A.Near i z 0.03 := ⟨w,hw,by linarith [A.tiny.2]⟩
  have n' : A.Near j z 0.03 := A.near_move h (by rw [dist_self]; linarith [A.tiny.2])
  have k : 0.4 ≤ gp (A.sh p) (A.foot j p) z := by
    linarith [A.foot_product p h,A.tiny.2]
  apply A.unique_lane near n' _ (by linarith : 0.14 ≤ gp (A.sh p) (A.foot j p) z)
  have t := A.gate i p _ a
  unfold gp at t k ⊢
  rw [dist_self] at t
  linarith [dist_triangle z (A.sh p) (A.foot j p),dist_triangle z (A.foot i p) (A.sh p),
    dist_comm (A.foot i p) (A.sh p),A.tiny.2]

end Atlas
end Engel.Cone
