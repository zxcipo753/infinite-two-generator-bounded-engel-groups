module

public import Engel.PortalShadow

@[expose] public section

namespace Engel.Cone
variable {X Z I : Type} [MetricSpace X] [MetricSpace Z] {D R : ℝ}

namespace Atlas
variable (A : Atlas X Z I D R) {i j : I} {p q u : Z} {x y z : X} {s t : ℝ}

theorem lane (h : A.Near i z 0.03) (d : 0.14 ≤ gp x (A.foot i p) z)
    (a : dist z y + dist y x = dist z x) (l : 0.05 ≤ dist z y)
    (r : dist z y ≤ 0.12) : A.Near i y (5*D) := by
  obtain ⟨b,m,e⟩ := h
  have f : gp x z y ≤ 0 := by
    rw [gp,dist_comm y z,dist_comm x z]; linarith
  have g : 0+D < gp x (A.foot i p) y := by
    unfold gp at d ⊢
    linarith [dist_triangle z y x,dist_triangle z y (A.foot i p),A.tiny.2]
  have k := gp_turn A.hyp f g
  have u : 0+D+D < gp z b y := by
    unfold gp
    linarith [dist_triangle y b z,dist_comm y z,dist_comm b z,A.tiny.2]
  have v := gp_turn A.hyp k u
  obtain ⟨w,hw,t⟩ := A.qc i _ (A.mem i p) _ m y
  exact ⟨w,hw,by linarith⟩

theorem unique_lane (a : A.Near i z 0.03) (b : A.Near j z 0.03)
    (c : 0.14 ≤ gp (A.sh p) (A.foot i p) z) (d : 0.14 ≤ gp (A.sh p) (A.foot j p) z) :
    i = j := by
  have l : 0.14 ≤ dist z (A.sh p) := by
    unfold gp at c; linarith [dist_triangle z (A.sh p) (A.foot i p)]
  obtain ⟨x,hx,dx,_⟩ := A.seg z (A.sh p) 0.06 (by norm_num) (by linarith)
  obtain ⟨y,hy,dy,_⟩ := A.seg z (A.sh p) 0.11 (by norm_num) (by linarith)
  apply A.separate i j x y _ (by linarith [dist_triangle z x y])
  rintro k (h|h) v (e|e) <;> subst k v
  · exact A.lane a c hx (by linarith) (by linarith)
  · exact A.lane a c hy (by linarith) (by linarith)
  · exact A.lane b d hx (by linarith) (by linarith)
  exact A.lane b d hy (by linarith) (by linarith)

theorem reaches (a : A.Near i z 0.03) (e : A.Far i p y) (l : dist z y ≤ 0.01) :
    A.top i p < R ∨ 0.14 ≤ gp (A.sh p) (A.foot i p) z := by
  rcases e with e|e
  · exact Or.inl e
  right
  linarith [A.foot_product p a,dist_triangle y z (A.foot i p),dist_comm z y,A.tiny.2]

theorem shared_lane (a : A.Near i z 0.03) (b : A.Near j z 0.03)
    (c : A.Far i p z) (d : A.Far j p y) (l : dist z y ≤ 0.01) : i = j := by
  have a' := A.reaches a c (by rw [dist_self]; norm_num)
  have b' := A.reaches b d l
  rcases a' with e|e <;> rcases b' with f|f
  · exact A.unique _ _ _ e f
  · apply A.unique_lane a b _ f
    rw [← A.own i p e,gp,dist_self]
    unfold gp at f
    linarith [dist_triangle z (A.sh p) (A.foot j p)]
  · apply A.unique_lane a b e
    rw [← A.own j p f,gp,dist_self]
    unfold gp at e
    linarith [dist_triangle z (A.sh p) (A.foot i p)]
  exact A.unique_lane a b e f

theorem deep_eq (a : A.Deep i p q z) (b : A.Deep j p q y) (d : dist z y ≤ 0.01) :
    i = j :=
  A.shared_lane (A.near_move a.2.1 (by rw [dist_self]; norm_num))
    (A.near_move b.2.1 (by linarith)) a.2.2.1 b.2.2.1 d

end Atlas
end Engel.Cone
