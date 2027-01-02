module

public import Engel.OrbitHull
public import Engel.ElementaryAxes

@[expose] public section

namespace Engel.Stage
open Cone Metric Subgroup
variable {Y : Stage} {D t B : ℝ} {g h : Y.G} {γ : ℝ → Y.X}

theorem hull_fixed (D : ℝ) {E : Subgroup Y.G} (hg : g ∈ E) :
    (g • ·) '' Y.orbitHull D E = Y.orbitHull D E := by
  have eq : E.map (MulAut.conj g).toMonoidHom = E := by
    ext a
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact E.mul_mem (E.mul_mem hg hx) (E.inv_mem hg)
    intro ha
    exact ⟨_,E.mul_mem (E.mul_mem (E.inv_mem hg) ha) hg,by
      simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply]; group⟩
  rw [← orbit_hull_image,eq]

variable [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (inf : ¬ IsOfFinOrder g) (axis : Y.AxisLine g γ)

include cover seg hyp hd inf axis in
theorem axial_core_subset :
    Y.LineCore (Y.orbitSet (powerGroup g) Y.base) ⊆ Y.LineCore (Set.range γ) := by
  rw [orbit_core_base _ Y.base (γ 0)]
  obtain ⟨n,q,hn,s⟩ := straight_power cover seg hyp hd inf (γ 0)
  have ni : ¬ IsOfFinOrder (g^n) := fun e => inf (IsOfFinOrder.of_pow e hn.ne')
  obtain ⟨t,_,st⟩ := stable_exists (Y := Y) (g^n)
  apply core_nearby (B := Y.disp (g^n) (γ 0) + 2*(q+4*D) + 2*D + 200*D)
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨k,hk⟩ := s.near_power ni (powerGroup_pow ha n)
  exact ⟨_,⟨0+k*t,rfl⟩,(dist_triangle _ ((g^n)^k • γ 0) _).trans
    (add_le_add ((dist_comm _ _).trans_le hk) (axis_translation hyp hd (axis.pow hn) st k 0))⟩

include cover seg hyp hd inf axis in
theorem axial_tube {x : Y.X} (hx : x ∈ Y.orbitHull D (powerGroup g)) :
    ∃ s, dist x (γ s) ≤ 10005*D := by
  have bound (w : Y.X) (hw : w ∈ Y.LineCore (Y.orbitSet (powerGroup g) Y.base)) :
      infDist w (Set.range γ) ≤ 5*D := by
    obtain ⟨s,hs⟩ := axis.1.nearest w
    have near (t) : dist w (γ s) ≤ dist w (γ t) :=
      hs.trans_le (infDist_le_dist_of_mem ⟨t,rfl⟩)
    obtain ⟨_,⟨t,rfl⟩,_,a⟩ := away_from_core hyp hd.le
      (axial_core_subset cover seg hyp hd inf axis hw) (γ s) 0
    linarith [closest_product hyp axis.1 near t,dist_comm (γ s) w]
  let S := Y.LineCore (Y.orbitSet (powerGroup g) Y.base)
  have ne : S.Nonempty := ⟨γ 0,axis.in_core (powerGroup_self g) 0⟩
  change infDist x S ≤ 10000*D at hx
  obtain ⟨u,e⟩ := axis.1.nearest x
  refine ⟨u,?_⟩
  have low : infDist x (Set.range γ) - 5*D ≤ infDist x S := by
    apply (le_infDist ne).mpr
    intro w hw
    have h : infDist x (Set.range γ) ≤ infDist w (Set.range γ) + dist x w :=
      infDist_le_infDist_add_dist
    linarith [bound w hw]
  linarith

include cover seg hyp hd inf axis in
theorem axial_move (st : Y.Stable g t) (ht : 0 ≤ t)
    {x : Y.X} {b : ℝ} (hx : infDist x (Y.orbitHull D (powerGroup g)) ≤ b) :
    Y.disp g x ≤ t + 20058*D + 2*b := by
  have ne : (Y.orbitHull D (powerGroup g)).Nonempty :=
    ⟨_,axis.in_hull (powerGroup_self _) hd.le 0⟩
  obtain ⟨w,hw,e⟩ := (collar_closed _ _).exists_infDist_eq_dist ne x
  change infDist x (Y.orbitHull D (powerGroup g)) = dist x w at e
  obtain ⟨s,hs⟩ := axial_tube cover seg hyp hd inf axis hw
  linarith [axis_move hyp hd axis st ht s,disp_base_change g x (γ s),dist_triangle x w (γ s)]

/-- Bounded displacement on one forward power orbit forces the
element to centralize a nonzero power. -/
theorem bounded_on_powers (g h : Y.G) (x : Y.X) (m : ∀ n : ℕ, Y.disp h (g^n • x) ≤ B) :
    h ∈ powerGroup g := by
  have := (finite_movers x B).to_subtype
  let a : ℕ → {z : Y.G | Y.disp z x ≤ B} := fun n =>
    ⟨right h (g^n),by rw [Set.mem_ofPred_eq,disp_conjugate]; exact m n⟩
  have bad : ¬ Function.Injective a := fun inj => (inferInstance : Infinite ℕ).not_finite
    (Finite.of_injective _ inj)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,e,ne⟩ := bad
  have eq : (g^i)⁻¹*h*g^i = (g^j)⁻¹*h*g^j := congrArg Subtype.val e
  have nz : (i:ℤ)-j ≠ 0 := by omega
  refine ⟨_,_,nz,nz,?_⟩
  rw [MulAut.conj_apply,zpow_sub,zpow_natCast,zpow_natCast]
  calc
    _ = g^i*((g^i)⁻¹*h*g^i)*(g^j)⁻¹*h⁻¹ := by group
    _ = _ := by rw [eq]; group

include cover seg hyp hd inf axis in
theorem axial_stabilizer (h : Y.G) :
    (h • ·) '' Y.orbitHull D (powerGroup g) = Y.orbitHull D (powerGroup g) ↔ h ∈ powerGroup g := by
  refine ⟨fun fix => ?_,hull_fixed D⟩
  obtain ⟨t,ht,st⟩ := stable_exists (Y := Y) g
  apply powerGroup_rigidity inf (powerGroup_cyclic cover seg hyp hd inf) h
  apply bounded_on_powers g _ (γ 0) (B := t + 20058*D + 2*0)
  intro n
  have mem (k : Y.G) (eq : (k • ·) '' Y.orbitHull D (powerGroup g) = Y.orbitHull D (powerGroup g))
      (z : Y.X) (hz : z ∈ Y.orbitHull D (powerGroup g)) : k • z ∈ Y.orbitHull D (powerGroup g) :=
    eq ▸ Set.mem_image_of_mem (k • ·) hz
  have inside := mem h fix _ (mem (g^n) (hull_fixed D
    ((powerGroup g).pow_mem (powerGroup_self _) n)) _ (axis.in_hull (powerGroup_self g) hd.le 0))
  rw [← show right g h = h⁻¹*g*h from rfl,disp_conjugate]
  exact axial_move cover seg hyp hd inf axis st ht (infDist_zero_of_mem inside).le

end Engel.Stage
