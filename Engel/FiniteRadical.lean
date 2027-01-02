module

public import Engel.SharpMixed

@[expose] public section

namespace Engel.Stage
open Subgroup Bounds Factors
variable {Y : Stage} {D q ρ d R : ℝ} {σ : NC.Size}

/-- A step outside two arbitrarily large end neighbourhoods. -/
theorem middle_step {v : ℕ → Y.X} {n : ℕ} {B L : ℝ}
    (mesh : ∀ i < n, dist (v i) (v (i+1)) ≤ L) (pos : 0 ≤ L) (nn : 0 ≤ B)
    (far : 2*B + 3*L < dist (v 0) (v n)) :
    ∃ j < n, ∀ i ∈ ({j,j+1} : Set ℕ), B < dist (v i) (v 0) ∧ B < dist (v i) (v n) := by
  classical
  have ex : ∃ j, B+L < dist (v 0) (v j) := ⟨n,by linarith⟩
  have lo := Nat.find_spec ex
  have hi := Nat.find_min' ex (m := n) (by linarith)
  have nz : Nat.find ex ≠ 0 := by intro e; rw [e,dist_self] at lo; linarith
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have prev := Nat.find_min ex (m := j) (by omega)
  rw [e] at lo
  have h : j < n := by omega
  have t := dist_triangle (v 0) (v j) (v (j+1))
  have step := mesh j h
  refine ⟨j,h,?_⟩
  rintro i (hi|hi) <;> subst i
  · rw [dist_comm _ (v 0)]
    constructor <;> linarith [dist_triangle (v 0) (v j) (v n)]
  rw [dist_comm _ (v 0)]
  constructor <;> linarith [dist_triangle (v 0) (v (j+1)) (v n)]

theorem center_at_step {v : ℕ → Y.X} {n i : ℕ} (br : Broken v n q D)
    (seg : Y.Segments) (hd : 0 < D) (hi : i ≤ n) {z w : Y.X} {B : ℝ}
    (l : dist (v 0) z ≤ B) (r : dist (v n) w ≤ B)
    (far : B+2*q+8*D < dist (v i) (v 0) ∧ B+2*q+8*D < dist (v i) (v n))
    (a : Y.G) (hz : Y.disp a z ≤ 4*D) (hw : Y.disp a w ≤ 4*D) :
    Y.disp a (v i) ≤ 2*q+20*D := by
  have ang := change_ends br.hyp hd (br.vertex (Nat.zero_le i) hi le_rfl) l r
    (by linarith [far.1]) (by linarith [far.2])
  have ch : Chord z w {p | dist z p + dist p w = dist z w} := by
    intro s hs ht
    obtain ⟨p,_,e,f⟩ := seg z w s hs ht
    exact ⟨p,show dist z p + dist p w = dist z w by linarith,e,f⟩
  obtain ⟨p,hp,bound⟩ := chord_point br.hyp ch (v i)
  linarith [segment_disp br.hyp hz hw hp,disp_base_change a (v i) p]

namespace TwoPoles
variable (P : TwoPoles Y (NC.Cp σ) D ρ d R)

theorem vertices_far (B : ℝ) : ∃ x ∈ P.vertices, ∃ y ∈ P.vertices, B < dist x y := by
  obtain ⟨z,hz⟩ := exists_ne (1 : NC.Cp σ)
  obtain ⟨t,pos,st⟩ := P.positive (cross_word (i := false) hz hz).1
  obtain ⟨n,hn⟩ := powers_escape st pos (P.p false) (B + 8*ρ + 1)
  have big := hn n le_rfl
  unfold disp at big
  rw [← map_pow] at big
  obtain ⟨x,hx,dx⟩ := P.near_pole 1 false
  rw [map_one,one_smul] at dx
  let u := (inc false z * inc true z)^n
  obtain ⟨y,hy,dy⟩ := P.near_pole u false
  change B + 8*ρ + 1 ≤ dist (P.p false) (P.f u • P.p false) at big
  exact ⟨_,hx,_,hy,by linarith [dist_triangle (P.p false) x (P.f u • P.p false),
    dist_triangle_right x (P.f u • P.p false) y]⟩

theorem orbit_centers (N : Subgroup Y.G) (norm : P.f.range ≤ normalizer (N : Set Y.G))
    (z : Y.X) (center : ∀ g ∈ N, Y.disp g z ≤ 4*D) (x) (hx : x ∈ P.vertices) :
    ∃ y, dist x y ≤ max (dist (P.p false) z) (dist (P.p true) z) ∧
      ∀ g ∈ N, Y.disp g y ≤ 4*D := by
  obtain ⟨w,b,_,rfl⟩ := hx
  refine ⟨P.f w • z,by rw [Y.iso]; cases b; exact le_max_left _ _; exact le_max_right _ _,?_⟩
  intro g hg
  have m := norm (show (P.f w)⁻¹ ∈ P.f.range from P.f.range.inv_mem ⟨w,rfl⟩)
  have h := center _ ((mem_normalizer_iff.mp m g).mp hg)
  rw [inv_inv,disp,mul_smul,mul_smul,← Y.iso (P.f w) z,smul_inv_smul] at h
  exact h

/-- Move an approximate finite-group center to both ends of a long
row. At an internal step every element of the group is a small mover. -/
theorem finite_step (seg : Y.Segments) (N : Subgroup Y.G) (fin : Finite N)
    (norm : P.f.range ≤ normalizer (N : Set Y.G)) :
    ∃ x y, (∃ (w : NC.PairFree σ) (j : Bool),
      dist x (P.f w • P.p j) ≤ 4*ρ ∧ dist y (P.f w • P.p (!j)) ≤ 4*ρ) ∧
      ∀ g ∈ N, Y.Moves x y (2*(15*ρ)+20*D) g := by
  obtain ⟨z,cen⟩ := finite_center seg P.hyp N fin
  let B := max (dist (P.p false) z) (dist (P.p true) z)
  let M := B + 2*(15*ρ)+8*D
  have nn : 0 ≤ M := by
    have := P.delta
    have hp : 0 < ρ := this.trans_le P.scale
    unfold M B; positivity
  obtain ⟨x,hx,y,hy,far⟩ := P.vertices_far (2*M+3*(4*(d+R)))
  obtain ⟨s,ds,cs⟩ := P.orbit_centers N norm z cen x hx
  obtain ⟨t,dt,ct⟩ := P.orbit_centers N norm z cen y hy
  obtain ⟨n,v,rfl,rfl,br,_,edge⟩ := P.path hx hy
  have mesh (i) (hi : i < n) : dist (v i) (v (i+1)) ≤ 4*(d+R) := by
    obtain ⟨_,_,h,k⟩ := edge i hi
    exact P.mesh h k (by linarith [P.scale,P.delta,P.allowance,P.gap])
  obtain ⟨j,hj,mid⟩ := middle_step mesh (by linarith [P.scale,P.delta,P.allowance,P.gap]) nn far
  refine ⟨_,_,edge j hj,fun g hg => ?_⟩
  exact ⟨center_at_step br seg P.delta hj.le ds dt (mid j (Set.mem_insert _ _)) g (cs _ hg) (ct _ hg),
    center_at_step br seg P.delta hj ds dt (mid _ (Set.mem_insert_of_mem _ rfl)) g (cs _ hg) (ct _ hg)⟩

end TwoPoles

/-- The edge kernel contains every finite subgroup normalized by
the two long-edge generators, even outside the pair candidate. -/
theorem Bridge.largest_finite {u : ℕ} {a b : Y.G} {x y l r : Y.X}
    (h : Y.Bridge u a b x y l r) (geo : Geometry Y) (ret : Y.PairData u σ)
    (cls : σ.c = c u) (N : Subgroup Y.G) (fin : Finite N)
    (norm : (h.poles geo ret).f.range ≤ normalizer (N : Set Y.G)) :
    N ≤ Y.edgeKernel u a b l r := by
  obtain ⟨s,t,⟨w,j,l,r⟩,all⟩ := (h.poles geo ret).finite_step geo.segments N fin norm
  intro g hg
  have mv := all g hg
  refine h.step_test geo ret cls w j l r g ?_
  exact ⟨mv.1.trans (by linarith [(row_room u).2]),mv.2.trans (by linarith [(row_room u).2])⟩

end Engel.Stage
