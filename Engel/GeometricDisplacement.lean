module

public import Engel.PowerGeometry
public import Engel.VirtuallyCyclic
public import Engel.Variable

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y : Stage} [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
variable {D : ℝ} {g : Y.G} {p c : ℕ}

theorem bounded_representatives (F : Subgroup Y.G) (a : F) (x : Y.X) (R : ℝ)
    (near : ∀ h : F, ∃ l : ℤ, dist (a.val^l • x) (h.val • x) ≤ R) :
    Group.IsVirtuallyCyclic F := by
  let S := {u : F | Y.disp u.val x ≤ R}
  have fin := (finite_movers x R).to_subtype
  have : Finite S := Finite.of_injective
    (fun u : S => (⟨u.val.val,u.property⟩ : {v : Y.G | Y.disp v x ≤ R}))
    (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun t : {v : Y.G | Y.disp v x ≤ R} => t.val) e)))
  refine ⟨zpowers a,inferInstance,finiteIndex_iff_finite_quotient.mpr ?_⟩
  apply Finite.of_surjective (fun u : S => (u.val : F ⧸ zpowers a))
  intro v
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective v
  obtain ⟨l,e⟩ := near h⁻¹
  let u : F := h * a^l
  have m : u ∈ S := by
    change dist x (u.val • x) ≤ R
    unfold u
    rw [coe_mul,coe_zpow,mul_smul,← Y.iso h.val⁻¹,inv_smul_smul,dist_comm]
    exact e
  refine ⟨⟨u,m⟩,QuotientGroup.eq.mpr ?_⟩
  change u⁻¹*h ∈ zpowers a
  unfold u
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  exact (zpowers a).inv_mem ((zpowers a).zpow_mem (mem_zpowers _) _)

/-- The commensurator contains its cyclic subgroup with finite index. -/
theorem powerGroup_cyclic (cover : Y.CompactCover) (seg : Y.Segments)
    (hyp : Hyperbolic Y.X D) (hd : 0 < D) (inf : ¬ IsOfFinOrder g) :
    Group.IsVirtuallyCyclic (powerGroup g) := by
  obtain ⟨n,q,hn,s⟩ := straight_power cover seg hyp hd inf Y.base
  have ig : ¬IsOfFinOrder (g^n) := fun t => inf (IsOfFinOrder.of_pow t hn.ne')
  exact bounded_representatives (powerGroup g)
    ⟨g^n,(powerGroup g).pow_mem (powerGroup_self _) n⟩ Y.base
    (Y.disp (g^n) Y.base + 2*(q+4*D) + 2*D)
    (fun h => s.near_power ig (powerGroup_pow h.property n))

def elementaryData (cover : Y.CompactCover) (seg : Y.Segments)
    (hyp : Hyperbolic Y.X D) (hd : 0 < D) (hist : History c p Y.G) (odd : Odd p) :
    ElementaryData Y.G where
  E := powerGroup
  cyclic _ hi := powerGroup_cyclic cover seg hyp hd hi
  contains g _ := powerGroup_self g
  maximal _ hi _ vc := powerGroup_maximal vc hi
  rigidity _ hi := powerGroup_rigidity hi (powerGroup_cyclic cover seg hyp hd hi)
  torsion := vc_torsion hist odd

/-- Proposition 5.4. The finite history and the bound at b are the induction
hypotheses. The construction of elementary subgroups uses the geometric action. -/
theorem geometric_displacement (cover : Y.CompactCover) (seg : Y.Segments)
    (hyp : Hyperbolic Y.X D) (hd : 0 < D) (hist : History c p Y.G) (odd : Odd p)
    {d b A : ℝ} (hb : 100*D ≤ b) (ha : 0 ≤ A) (initial : Y.DisplacementBound b A)
    (dd : 0 ≤ d) : Y.DisplacementBound d (A + 100*((c:ℝ)+12)*(d+b)) :=
  variable_displacement seg hyp hd hist (elementaryData cover seg hyp hd hist odd)
    hb ha initial dd

end Engel.Stage
