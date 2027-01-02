module

public import Engel.Edge
public import Engel.AxisOrbit
public import Engel.GeometricDisplacement

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G] {c p : ℕ}

theorem central_power (hist : History c p G) (odd : Odd p)
    {F : Subgroup G} (vc : Group.IsVirtuallyCyclic F) {g : G} (mem : g ∈ F)
    (inf : ¬ IsOfFinOrder g) :
    ∃ n : ℕ, 0 < n ∧ ∀ h ∈ F, Commute h (g^n) := by
  have : Infinite F := ⟨fun fin => inf (NC.finite_order F _ mem)⟩
  have ht (x : F) (hx : IsOfFinOrder x) : x^p = 1 := by
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
    exact Subtype.ext (torsion_power hist x.val (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n,hn,congrArg Subtype.val e⟩))
  obtain ⟨C,hc,fi,hn⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal F
  have cen := (central_cycle odd ht C).1 (C.pow_index_mem (⟨g,mem⟩ : F))
  exact ⟨C.index,Nat.pos_of_ne_zero fi.index_ne_zero,fun h hh =>
    congrArg Subtype.val (mem_center_iff.mp cen (⟨h,hh⟩ : F))⟩

namespace Stage
open Cone
variable {Y : Stage} {g h : Y.G} {γ : ℝ → Y.X} {t D : ℝ}

theorem parallel_commuting (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (axis : Y.AxisLine g γ) (st : Y.Stable g t) (pos : 0 < t) (comm : Commute h g) :
    ∃ M, ∀ s, Y.disp h (γ s) ≤ M := by
  refine ⟨Y.disp h (γ 0)+2*(t+200*D),fun s => ?_⟩
  obtain ⟨i,lo,hi⟩ := ConeAction.grid_interval pos 0 s
  rw [Int.cast_add,Int.cast_one] at hi
  have mv := axis_translation hyp hd axis st i 0
  have d := dist_triangle_left (γ s) (g^i • γ 0) (γ (0+i*t))
  rw [dist_comm (γ (0+i*t)) (g^i • γ 0),axis.1,abs_of_nonpos (by linarith)] at d
  have eq : Y.disp h (g^i • γ 0) = Y.disp h (γ 0) := by
    rw [disp,← mul_smul,(comm.zpow_right i).eq,mul_smul,Y.iso]; rfl
  linarith [disp_base_change h (γ s) (g^i • γ 0)]

theorem elementary_width [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (hist : History c p Y.G) (odd : Odd p) (width : Y.AxisWidth) :
    Y.Width (elementaryData cover seg hyp hd hist odd) (10^20) := by
  intro a inf
  obtain ⟨γ,ax⟩ := axis_exists cover seg hyp hd inf
  obtain ⟨t,ht,st⟩ := positive_length cover seg hyp hd inf
  obtain ⟨n,hn,comm⟩ := central_power hist odd (powerGroup_cyclic cover seg hyp hd inf)
    (powerGroup_self _) inf
  refine ⟨γ,ax.1,fun h hh => parallel_commuting hyp hd (ax.pow hn) (st.pow n)
    (mul_pos (Nat.cast_pos.mpr hn) ht) (comm h hh),?_⟩
  intro x
  obtain ⟨s,e⟩ := ax.1.nearest x
  exact ⟨s,e.trans_le (width a inf γ ax x)⟩

end Stage
end Engel
