module

public import Engel.RealizedFamily

@[expose] public section

namespace Engel.Cone.Family
open Subgroup NC SemidirectProduct Real
variable {Y : Stage} {L ρ : ℝ} (P : Family Y L ρ)

/-- Data strictly before taking a normal closure. In particular, the
kernel in the comap is the local subgroup on just this piece. -/
def Presentation (W : P.Index) (r : Size) : Prop :=
  ∃ (K : Subgroup Y.G) (_ : Finite K) (α : Cp r →* MulAut K)
    (g : Y.G), g ∈ normalizer (K : Set Y.G) ∧
    (∀ x : K, (α (.ofAdd 1) x).val = g*x.val*g⁻¹) ∧
    ((∃ i : AxialE r α →* Y.G, Function.Injective i ∧ i.range = P.E W ∧
      (P.N W).comap i = (axialMap r α).ker) ∨
     ∃ (i : PairE r α →* Y.G) (w : Y.G), Function.Injective i ∧ i.range = P.E W ∧
      (P.N W).comap i = (pairMap r α).ker ∧
      (let a := i (inr (Factors.inc false (.ofAdd 1)))
       let y := i (inr (Factors.inc true (.ofAdd 1)))
       w*a*w⁻¹ = y ∧ ∀ x : K, w⁻¹*i (inl x)*w = a⁻¹*i (inl x)*a))

def LongCosets : Prop :=
  ∀ W, ∀ g ∈ P.E W, ¬ IsOfFinOrder g → ∀ z ∈ P.E W, IsOfFinOrder z → g*z⁻¹ ∈ P.N W →
    ∃ t, Y.Stable g t ∧ L*(10*π*sinh ρ) ≤ t

def Axes : Prop :=
  ∀ W, ∀ g ∈ P.E W, ¬ IsOfFinOrder g →
    ∃ γ, Y.AxisLine g γ ∧ ∀ t, P.φ (γ t) ∈ W.val.carrier

namespace Realization
variable {P} (R : P.Realization)

theorem restricted_kernel {H : Type} [Group H] (W : P.Index) (i : H →* Y.G)
    (im : i.range = P.E W) : R.f.ker.comap i = (P.N W).comap i := by
  ext x
  have hx : i x ∈ P.E W := im ▸ (show i x ∈ i.range from ⟨x,rfl⟩)
  rw [mem_comap,mem_comap,← R.inter W,mem_inf,and_iff_right hx]

theorem stabilizers {P : Family Y L (10^35)} (R : P.Realization) {r : Size} (models : ∀ W, P.Presentation W r)
    (v : R.A.nodes) : R.A.StabilizerInput v r := by
  obtain ⟨W,_,eq⟩ := R.identify v
  obtain ⟨K,fin,α,g,hg,act,kind⟩ := models W
  refine ⟨K,fin,α,g,hg,act,?_⟩
  rcases kind with ⟨i,inj,im,h⟩|⟨i,w,inj,im,h,k⟩
  · exact Or.inl ⟨i,inj,im.trans eq.symm,(R.restricted_kernel W i im).trans h⟩
  exact Or.inr ⟨i,w,inj,im.trans eq.symm,(R.restricted_kernel W i im).trans h,k⟩

theorem length_floor (long : P.LongCosets) : R.A.LengthFloor := by
  intro v g hg old inf
  obtain ⟨W,_,eq⟩ := R.identify v
  obtain ⟨B,sub,fin,mem⟩ := old
  obtain ⟨z,hz,e⟩ := mem (Set.mem_singleton _)
  have lz := sub hz
  rw [eq] at hg lz
  apply long W g hg inf z lz (NC.finite_order B z hz)
  rw [← R.inter,mem_inf,MonoidHom.mem_ker,map_mul,map_inv,e,mul_inv_cancel]
  exact ⟨(P.E W).mul_mem hg ((P.E W).inv_mem lz),rfl⟩

theorem attached_axes {P : Family Y L (10^35)} (R : P.Realization) (axes : P.Axes) :
    R.A.ConeAxes := by
  apply R.A.axes_on_rims P.strong P.φ R.ι R.metric R.base R.tips
  intro W g fix
  apply axes W g
  rw [P.mem_E,← fixes_apex (ρ := (10:ℝ)^35) P.strong P.inv]
  apply R.ι.injective
  rw [R.action,fix]

theorem fixed (W : P.Index) :
    ∃ v : R.A.nodes, ∀ g ∈ P.E W, R.f g • v.val = v.val := by
  have tip : R.ι (.apex W) ∈ R.A.apex := by rw [R.tips]; exact ⟨W,rfl⟩
  refine ⟨⟨_,_,tip,rfl⟩,fun g hg => ?_⟩
  change R.f g • R.A.project (R.ι (.apex W)) = _
  rw [← R.A.equiv,← R.action,(fixes_apex P.strong P.inv W g).mpr ((P.mem_E W g).mp hg)]

theorem torsion (W : P.Index) (g : Y.G) (hg : g ∈ P.E W) : IsOfFinOrder (R.f g) := by
  have := R.geom.proper
  have := R.geom.discrete
  obtain ⟨v,h⟩ := R.fixed W
  let Q := MulAction.stabilizer R.Z.G v.val
  have : Finite Q := ((Stage.finite_movers v.val 0).subset
    (show (Q : Set R.Z.G) ⊆ _ from fun u hu => by
      change dist v.val (u • v.val) ≤ 0
      rw [show u • v.val = v.val from hu,dist_self])).to_subtype
  exact NC.finite_order Q _ (h g hg)

end Realization
end Engel.Cone.Family
