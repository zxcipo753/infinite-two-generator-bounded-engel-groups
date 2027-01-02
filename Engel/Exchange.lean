module

public import Engel.PassageTheorem

@[expose] public section

namespace Engel
variable {X : Type} [MetricSpace X] {D : ℝ}

theorem cross_distance (hyp : Hyperbolic X D) (x y u v : X) :
    dist u v + dist x y ≤ max (dist x u + dist y v) (dist x v + dist y u) + 2*D := by
  have h := hyp x y v u
  rcases le_total (gp x v u) (gp y v u) with e|e
  · rw [min_eq_left e] at h
    unfold gp at h
    linarith [dist_comm u y,le_max_right (dist x u + dist y v) (dist x v + dist y u)]
  rw [min_eq_right e] at h
  unfold gp at h
  linarith [dist_comm u x,le_max_left (dist x u + dist y v) (dist x v + dist y u)]

theorem segment_radius (hyp : Hyperbolic X D) {x y z v : X} {r : ℝ}
    (on : dist x z + dist z y = dist x y) (a : dist x v ≤ r) (b : dist y v ≤ r) :
    dist z v ≤ r+2*D := by
  have h := cross_distance hyp x y z v
  have c := max_le
    (show dist x z + dist y v ≤ dist x y + r by linarith [dist_nonneg (x := z) (y := y)])
    (show dist x v + dist y z ≤ dist x y + r by
      linarith [dist_comm z y,dist_nonneg (x := x) (y := z)])
  linarith

def Stage.Exchanges (Z : Stage) (g : Z.G) (x y : Z.X) (e : ℝ) : Prop :=
  dist (g • x) y ≤ e ∧ dist (g • y) x ≤ e

namespace Stage
variable {Z : Stage} {g : Z.G} {x y : Z.X} {e : ℝ}

theorem Exchanges.reverse (h : Z.Exchanges g x y e) : Z.Exchanges g y x e := ⟨h.2,h.1⟩

theorem Exchanges.twice (h : Z.Exchanges g x y e) : Z.disp (g^2) x ≤ 2*e := by
  rw [disp,pow_two,mul_smul,dist_comm]
  linarith [dist_triangle (g • g • x) (g • y) x,Z.iso g (g • x) y,h.1,h.2]

theorem Exchanges.far (h : Z.Exchanges g x y e) : dist x y-e ≤ Z.disp g x := by
  unfold disp
  linarith [dist_triangle x (g • x) y,h.1]

end Stage

namespace ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    {x y : Z.X} {e : ℝ} {g : Z.G}

theorem exchange_vertex (hyp : Hyperbolic Z.X (10^8)) (alt : A.SquareAlternative)
    (h : Z.Exchanges g x y e) (long : 10*10^20 + 3*e < dist x y) :
    ¬ Old f {g} ∧ ∃ v : A.nodes, g • v.val = v.val ∧
      dist x v.val ≤ 10^35 + e + 10^20 ∧ dist y v.val ≤ 10^35 + e + 10^20 ∧
      ∀ z, dist x z + dist z y = dist x y → dist z v.val ≤ 10^35 + e + 10^20 + 2*10^8 := by
  rcases alt g with small|⟨fresh,v,fix,_,near⟩
  · exfalso; linarith [small x,h.far,h.twice]
  have a : dist x v.val ≤ 10^35 + e + 10^20 := by linarith [near x,h.twice]
  have b : dist y v.val ≤ 10^35 + e + 10^20 := by linarith [near y,h.reverse.twice]
  exact ⟨fresh,v,fix,a,b,fun _ on => segment_radius hyp on a b⟩

theorem common_vertex (hyp : Hyperbolic Z.X (10^8)) {u v : A.nodes}
    (a : dist x u.val ≤ 10^35 + e + 10^20 + 2*10^8)
    (b : dist y u.val ≤ 10^35 + e + 10^20 + 2*10^8)
    (c : dist x v.val ≤ 10^35 + e + 10^20 + 2*10^8)
    (d : dist y v.val ≤ 10^35 + e + 10^20 + 2*10^8)
    (long : 2*(e+10^20)+10*10^8 < dist x y) : u = v := by
  by_contra ne
  have cap := max_le (add_le_add a d) (add_le_add c b)
  linarith [A.separated _ _ ne,cross_distance hyp x y u.val v.val]

theorem nested_exchange [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    (hyp : Hyperbolic Z.X (10^8)) (alt : A.SquareAlternative) {z : Z.X} {k : Z.G}
    (h : Z.Exchanges g x y e) (h' : Z.Exchanges k x z e)
    (on : dist x y + dist y z = dist x z) (long : 10*10^20 + 3*e < dist x y) :
    IsOfFinOrder (k*g⁻¹) := by
  obtain ⟨_,v,fix,a,b,_⟩ := A.exchange_vertex hyp alt h long
  obtain ⟨_,w,fix',c,_,d⟩ := A.exchange_vertex hyp alt h'
    (by linarith [dist_nonneg (x := y) (y := z)])
  have eq := A.common_vertex hyp (u := v) (v := w) (e := e) (x := x) (y := y)
    (by linarith) (by linarith) (by linarith) (d _ on) (by linarith [dist_nonneg.trans h.1])
  subst w
  let Q := MulAction.stabilizer Z.G v.val
  have : Finite Q := ((Stage.finite_movers v.val 0).subset
    (show (Q : Set Z.G) ⊆ _ from fun a ha => by
      change dist v.val (a • v.val) ≤ 0
      rw [show a • v.val = v.val from ha,dist_self])).to_subtype
  exact NC.finite_order Q _ (Q.mul_mem fix' (Q.inv_mem fix))

theorem exclude_exchanges [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    {r : NC.Size} (hl : 1 ≤ L) (compat : ∀ v, A.Compatible v r)
    (floor : A.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (seg' : Z.Segments)
    (hyp' : Hyperbolic Z.X (10^8)) (alt : A.SquareAlternative) {a h : Z.G}
    (inf : ¬ IsOfFinOrder a) (long : 10*10^20 + 3*e < dist x y) :
    ¬ ∀ i < 8, Z.Exchanges (rotation a h i) x y e := by
  intro swaps
  obtain ⟨_,v,_,vx,vy,_⟩ := A.exchange_vertex hyp' alt (swaps 0 (by decide)) long
  apply (A.node_conclusions hl compat floor hist seg hyp seg' hyp' v).2.1 a h inf
  intro i hi
  obtain ⟨fresh,w,fix,wx,wy,_⟩ := A.exchange_vertex hyp' alt (swaps i hi) long
  have eq := A.common_vertex hyp' (u := v) (v := w) (e := e) (x := x) (y := y)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith [dist_nonneg.trans (swaps i hi).1])
  exact ⟨by rw [eq]; exact fix,fresh⟩

end ConeAction
end Engel
