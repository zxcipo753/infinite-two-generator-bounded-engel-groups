module

public import Engel.OverlapSurvey

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

theorem arm_dist {g k : Y.G} {x z p : Y.X} (l : dist (g • p) x ≤ 10*R)
    (r : dist (k • p) z ≤ 10*R) : dist ((k*g⁻¹) • x) z ≤ 20*R := by
  have t := dist_triangle ((k*g⁻¹) • x) (k • p) z
  rw [mul_smul,Y.iso,← Y.iso g (g⁻¹ • x),smul_inv_smul,dist_comm x] at t
  rw [mul_smul]
  linarith

namespace TwoPoles
open Factors Subgroup NC
variable {σ : Size} (P : Y.TwoPoles (Cp σ) D ρ d R)

theorem edge_arm (S : Y.Scan γ A D R ρ) (l : 0 ≤ u-d) (r : u+d ≤ A)
    {v w : Factors.Star (Cp σ)} {j : Bool} (prev : P.EdgeAt γ (u-d) v (!j))
    (next : P.EdgeAt γ u w j) :
    Y.Arm γ A R u d (P.f w * (P.f v)⁻¹) := by
  obtain ⟨a,b⟩ := prev
  rw [Bool.not_not,sub_add_cancel] at b
  exact S.arm (by linarith [P.gap,S.pos]) l r (arm_dist a next.2) (arm_dist b next.1)

theorem neighbors_span (v : Factors.Star (Cp σ)) (j : Bool) {a b : Cp σ}
    (na : a ≠ 1) (nb : b ≠ 1) {N : Subgroup Y.G}
    (left : P.f v * (P.f (v*inc j a))⁻¹ ∈ N)
    (right : P.f (v*inc (!j) b) * (P.f v)⁻¹ ∈ N) : P.f.range ≤ N := by
  let f := (MulAut.conj (P.f v)).toMonoidHom
  have l : P.f (inc j a) ∈ N.comap f := by
    have t := N.inv_mem left
    rw [mul_inv_rev,inv_inv,map_mul] at t
    exact t
  have r : P.f (inc (!j) b) ∈ N.comap f := by rw [map_mul] at right; exact right
  have i := P.recover_generator na l
  have k := P.recover_generator nb r
  have aux : P.f.range ≤ N.comap f := by
    rw [P.generated]
    cases j
    · exact Bridge.span_le i k
    exact Bridge.span_le k i
  intro x hx
  have m : P.f v ∈ P.f.range := ⟨v,rfl⟩
  have t := aux (P.f.range.mul_mem (P.f.range.mul_mem (P.f.range.inv_mem m) hx) m)
  rw [mem_comap] at t
  simpa only [f,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_assoc,
    mul_inv_cancel,mul_one,mul_inv_cancel_left] using t

theorem window_turns {K E : Subgroup Y.G} (S : Y.Scan γ A D R ρ)
    (l : 0 ≤ o-d) (r : o+2*d ≤ A)
    (e : P.Window γ o) (form : E = K ⊔ P.f.range)
    (quiet : ∀ g ∈ K, Y.Quiet γ A R g)
    (test : ∀ t w j, P.EdgeAt γ t w j → Y.Detects γ R (t+d) d E)
    (marks : Y.MarkedWindow γ A R o (d/4)) :
    Y.View γ A R o d E := by
  obtain ⟨v,j,a,b,na,nb,left,mid,right⟩ := e
  have t := test _ _ _ left
  rw [sub_add_cancel] at t
  refine ⟨marks,t,test _ _ _ mid,?_⟩
  have dn := P.gap
  have pos := S.pos
  have i := P.edge_arm S l (by linarith) left mid
  have k := P.edge_arm S (u := o+d) (by linarith) (by linarith)
    (j := !j) (v := v) (by rw [add_sub_cancel_right,Bool.not_not]; exact mid) right
  have le : P.f.range ≤ E := by rw [form]; exact le_sup_right
  have mem (x y) : P.f x * (P.f y)⁻¹ ∈ E :=
    le (P.f.range.mul_mem ⟨x,rfl⟩ (P.f.range.inv_mem ⟨y,rfl⟩))
  refine ⟨_,mem _ _,_,mem _ _,i,k,fun N sub u v' => ?_⟩
  rw [form]
  exact sup_le (fun g hg => sub g (quiet g hg)) (P.neighbors_span v j na nb u v')

end TwoPoles
end Engel.Stage
