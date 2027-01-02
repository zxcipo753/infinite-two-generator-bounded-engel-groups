module

public import Engel.GlobalQuotient

@[expose] public section

namespace Engel.Cone.Family
open Subgroup
variable {Y : Stage} {L ρ : ℝ} (P : Family Y L ρ)

noncomputable def shiftPiece (g : Y.G) (W : P.Index) := translate P.strong P.inv g W

theorem shift_cancel (g : Y.G) (W : P.Index) :
    P.shiftPiece g⁻¹ (P.shiftPiece g W) = W := by
  unfold shiftPiece
  rw [← translate_mul,inv_mul_cancel,translate_one]

theorem fixed_carrier (g : Y.G) (W : P.Index) :
    P.shiftPiece g W = W ↔ g ∈ P.E W := by
  rw [P.mem_E]
  exact ⟨fun e => congrArg (fun V : P.Index => V.val.carrier) e,
    fun e => piece_ext P.strong e⟩

theorem move_stabilizer (W : P.Index) (g k : Y.G) :
    MulAut.conj g k ∈ P.E (P.shiftPiece g W) ↔ k ∈ P.E W := by
  rw [← P.fixed_carrier,← P.fixed_carrier,MulAut.conj_apply]
  unfold shiftPiece
  rw [← translate_mul,inv_mul_cancel_right,translate_mul]
  constructor
  · intro e
    have f := congrArg (P.shiftPiece g⁻¹) e
    exact (P.shift_cancel g _).symm.trans (f.trans (P.shift_cancel g _))
  intro e
  rw [e]

/-- Select one member of each orbit by choosing from the orbit set
itself. The chosen transporter need not be canonical. -/
theorem representatives :
    ∃ (B : P.Index → P.Index) (t : P.Index → Y.G),
      (∀ W, P.shiftPiece (t W) (B W) = W) ∧
      ∀ g W, B (P.shiftPiece g W) = B W := by
  let orbit (W : P.Index) := Set.range fun g : Y.G => P.shiftPiece g W
  have eq (g : Y.G) (W) : orbit (P.shiftPiece g W) = orbit W := by
    ext V
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨k*g,translate_mul _ _ _ _ _⟩
    rintro ⟨k,rfl⟩
    refine ⟨k*g⁻¹,?_⟩
    change P.shiftPiece (k*g⁻¹) (P.shiftPiece g W) = _
    rw [shiftPiece,translate_mul]
    exact congrArg (P.shiftPiece k) (P.shift_cancel g W)
  let B (W : P.Index) := Classical.choose (show (orbit W).Nonempty from Set.range_nonempty _)
  have chooseB (W : P.Index) : B W ∈ orbit W := Classical.choose_spec
    (show (orbit W).Nonempty from Set.range_nonempty _)
  have maps (W : P.Index) : ∃ k, P.shiftPiece k (B W) = W := by
    obtain ⟨g,e⟩ := chooseB W
    exact ⟨g⁻¹,by rw [← e]; exact P.shift_cancel g W⟩
  choose t ht using maps
  refine ⟨B,t,ht,fun g W => ?_⟩
  unfold B
  congr 1
  exact eq g W

theorem move_domain (g : Y.G) (W : P.Index) :
    ∃ K : Set (Direction (P.shiftPiece g W)), IsCompact K ∧
      ∀ x ∈ (P.shiftPiece g W).val.carrier, ∃ h ∈ (P.N W).map (MulAut.conj g).toMonoidHom,
        ∃ y ∈ K, h • x = y.x := by
  let t : Direction W → Direction (P.shiftPiece g W) :=
    fun d => ⟨g • d.x,in_translate P.strong P.inv g d.mem⟩
  have iso : Isometry t := Isometry.of_dist_eq fun d e =>
    translate_length P.strong P.inv P.iso g W d.mem e.mem
  obtain ⟨K,cov,all⟩ := P.compact W
  refine ⟨t '' K,cov.image iso.continuous,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,m,y,hy,e⟩ := all x hx
  refine ⟨_,⟨a,m,rfl⟩,_,⟨y,hy,rfl⟩,?_⟩
  change (g*a*g⁻¹) • (g • x) = g • y.x
  rw [mul_smul,inv_smul_smul,mul_smul,e]

theorem move_floor (g : Y.G) (W : P.Index)
    (k : Y.G) (m : k ∈ (P.N W).map (MulAut.conj g).toMonoidHom) (ne : k ≠ 1) (x : P.X) :
    Real.pi * Real.sinh ρ ≤ dist x (k • x) := by
  obtain ⟨a,ma,rfl⟩ := m
  have t := P.move W a ma (by rintro rfl; exact ne (map_one _)) (g⁻¹ • x)
  rw [← P.iso g,smul_inv_smul,← mul_smul,← mul_smul] at t
  exact t

end Engel.Cone.Family
