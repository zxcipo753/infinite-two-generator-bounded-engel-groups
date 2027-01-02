module

public import Engel.SharedEnds
public import Engel.IntrinsicCompact
public import Engel.MixedOverlap

@[expose] public section

namespace Engel.Stage
open Cone Metric
variable {Y : Stage} [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    {D L q T M : ℝ} {g : Y.G} {U V : Set Y.X}
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
include cover seg hyp hd

/-- A local subgroup containing any positive power of the translator
acts cocompactly in the intrinsic metric on its thickened hull. -/
theorem axial_domain {F : Set (Set Y.X)} {h : ∀ C ∈ F, Strong D C}
    {W : pieces D F h} (inf : ¬ IsOfFinOrder g)
    (car : W.val.carrier = Y.orbitHull D (powerGroup g))
    (N : Subgroup Y.G) {n : ℕ} (pos : 0 < n) (mem : g^n ∈ N) :
    ∃ K : Set (Direction W), IsCompact K ∧
      ∀ x ∈ W.val.carrier, ∃ a ∈ N, ∃ y ∈ K, a • x = y.x := by
  obtain ⟨γ,ax⟩ := axis_exists cover seg hyp hd inf
  obtain ⟨t,ht,st⟩ := positive_length cover seg hyp hd inf
  have ne : (Y.LineCore (Y.orbitSet (powerGroup g) Y.base)).Nonempty :=
    ⟨_,ax.in_core (powerGroup_self g) 0⟩
  apply compact_domain seg ne (by positivity : 0 < 10000*D) car N (γ 0) (10205*D+n*t)
  intro x hx
  rw [car] at hx
  obtain ⟨s,hs⟩ := axial_tube cover seg hyp hd inf ax hx
  obtain ⟨i,lo,hi⟩ := ConeAction.grid_interval (mul_pos (Nat.cast_pos.mpr pos) ht) 0 s
  rw [Int.cast_add,Int.cast_one] at hi
  have pe := ((powerGroup g).pow_mem (powerGroup_self g) n)
  have inside := Set.mem_image_of_mem (((g^n)^i)⁻¹ • ·) hx
  rw [hull_fixed D ((powerGroup g).inv_mem ((powerGroup g).zpow_mem pe i))] at inside
  refine ⟨_,N.inv_mem (N.zpow_mem mem i),car.symm ▸ inside,?_⟩
  rw [← Y.iso ((g^n)^i),smul_inv_smul]
  have step := axis_translation hyp hd (ax.pow pos) (st.pow n) i 0
  have a := dist_triangle_left (γ s) ((g^n)^i • γ 0) (γ (0+i*(n*t)))
  rw [ax.1,abs_of_nonpos (sub_nonpos.mpr lo),dist_comm (γ (0+i*(n*t)))] at a
  linarith [dist_triangle x (γ s) ((g^n)^i • γ 0)]

theorem EdgeRows.mixed_hulls (r : Y.EdgeRows U V D L q M) (ne : U.Nonempty)
    {E : Subgroup Y.G} (he : E ∈ Y.Axials T) (room : T+2*q+21000*D ≤ M)
    {x y : Y.X} (hx : infDist x U ≤ 5*D) (hy : infDist y U ≤ 5*D)
    (ix : infDist x (Y.orbitHull D E) ≤ 5*D) (iy : infDist y (Y.orbitHull D E) ≤ 5*D) :
    dist x y ≤ 2000*L := by
  obtain ⟨g,t,pos,st,le,rfl⟩ := he
  have inf := stable_infinite st pos
  obtain ⟨γ,ax⟩ := axis_exists cover seg hyp hd inf
  have sm {z : Y.X} (h : infDist z (Y.orbitHull D (powerGroup g)) ≤ 5*D) :
      Y.disp g z ≤ T+20068*D := by
    linarith [axial_move cover seg hyp hd inf ax st pos.le h]
  exact le_of_not_gt fun far => inf (r.torsion ne seg hd far hx hy
    (g := g) (b := T+20068*D) ⟨sm ix,sm iy⟩ (by linarith))

end Engel.Stage
