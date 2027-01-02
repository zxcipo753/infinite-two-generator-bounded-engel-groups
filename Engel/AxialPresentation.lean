module

public import Engel.OddTransfer
public import Engel.PairCosets
public import Engel.AxialSelection

@[expose] public section

namespace Engel.NC
open Subgroup SemidirectProduct
variable {G : Type} [Group G] {σ : Size} {K E : Subgroup G} {a : G}

structure AxisEmbedding (σ : Size) (E : Subgroup G) where
  K : Subgroup G
  finite : Finite K
  t : G
  inf : ¬ IsOfFinOrder t
  norm : t ∈ normalizer (K : Set G)
  α : Cp σ →* MulAut K
  action : ∀ x : K, (α (.ofAdd 1) x).val = t*x.val*t⁻¹
  i : AxialE σ α →* G
  inj : Function.Injective i
  im : i.range = E
  formula : ∀ v, i v = v.left.val * t^v.right.toAdd

theorem axial_action (hist : History σ.c σ.p G) [Finite K]
    (na : a ∈ normalizer (K : Set G)) :
    ∃ α : Cp σ →* MulAut K, ∀ z : Cyclic, ∀ x : K,
      (α (reduce σ z) x).val = a^z.toAdd*x.val*(a^z.toAdd)⁻¹ := by
  let u : normalizer (K : Set G) := ⟨a,na⟩
  let v := K.normalizerMonoidHom u
  obtain ⟨P,hP,_,realize⟩ := normalizer_actions hist K
  obtain ⟨b,hb,act⟩ := realize a na
  have pow : v^σ.p = 1 := by
    have bp : b^σ.p = 1 := congrArg Subtype.val (hP.2.2 ⟨b,hb⟩)
    ext x
    unfold v
    rw [← map_pow]
    change a^σ.p*x.val*(a^σ.p)⁻¹ = x.val
    have e := same_action_powers K a b na (fun y hy => (act y hy).symm)
      (σ.p:ℤ) x.val x.property
    rw [zpow_natCast,zpow_natCast,bp,one_mul,inv_one,mul_one] at e
    exact e
  let α := powers σ v pow
  have gen : α (.ofAdd 1) = v := by
    change v^(1:ZMod σ.p).val = v
    rw [ZMod.val_one,pow_one]
  refine ⟨α,fun z x => ?_⟩
  have eq : reduce σ z = (.ofAdd 1 : Cp σ)^z.toAdd := by
    apply Multiplicative.toAdd.injective
    change (z.toAdd : ZMod σ.p) = _
    simp [zsmul_eq_mul]
  rw [eq,map_zpow,gen]
  unfold v
  rw [← map_zpow]
  rfl

theorem axial_embedding (hist : History σ.c σ.p G) [Infinite E] [Group.IsVirtuallyCyclic E] :
    Nonempty (AxisEmbedding σ E) := by
  have ht (x : E) (hx : IsOfFinOrder x) : x^σ.p = 1 :=
    Subtype.ext (torsion_power hist x.val (order_map E.subtype hx))
  obtain ⟨C,hc,f,fin,_⟩ := cyclic_transfer (odd σ) ht
  obtain ⟨t,r,hr,_,_⟩ := transfer_coordinates f
  let K := f.ker.map E.subtype
  have : Finite K := ((Set.finite_coe_iff.mp fin).image E.subtype).to_subtype
  have nt : t.val ∈ normalizer (K : Set G) := by
    apply normalizes_finite
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨t*y*t⁻¹,(inferInstance : f.ker.Normal).conj_mem _ hy t,rfl⟩
  have inf : ¬ IsOfFinOrder (f t) := by
    intro bad
    have sub : f.range ≤ zpowers (f t) := by
      rintro _ ⟨x,rfl⟩
      exact mem_zpowers_iff.mpr ⟨_,hr x⟩
    have := bad.finite_zpowers
    have : Finite f.range := Finite.of_injective _ (inclusion_injective sub)
    exact (inferInstance : Infinite E).not_finite
      ((finite_iff_finite_and_finiteIndex f.ker).mpr ⟨fin,inferInstance⟩)
  have ti : ¬ IsOfFinOrder t.val := by
    intro bad
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp bad
    exact inf (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨n,hn,by rw [← map_pow,show t^n = 1 from Subtype.ext e,map_one]⟩)
  obtain ⟨α,act⟩ := axial_action hist nt
  let q : Cyclic →* G := MonoidHom.mk' (fun z => t.val ^ z.toAdd)
    (fun x y => zpow_add _ _ _)
  let i : AxialE σ α →* G := SemidirectProduct.lift K.subtype q
    (fun z => MonoidHom.ext (act z))
  have form (v : AxialE σ α) : i v = v.left.val*t.val^v.right.toAdd := rfl
  have ker (v) (h : i v = 1) : v = 1 := by
    rw [form] at h
    have eq := eq_inv_of_mul_eq_one_right h
    have mem : t.val^v.right.toAdd ∈ K := eq.symm ▸ K.inv_mem v.left.property
    obtain ⟨x,hx,hv⟩ := mem
    have e : x = t^v.right.toAdd := Subtype.ext hv
    have m : f t ^ v.right.toAdd = 1 := by rw [← map_zpow,← e]; exact hx
    have z := injective_zpow_iff_not_isOfFinOrder.mpr inf (m.trans (zpow_zero _).symm)
    rw [z,zpow_zero,mul_one] at h
    exact SemidirectProduct.ext (Subtype.ext h) (Multiplicative.toAdd.injective z)
  have inj : Function.Injective i := fun x y h =>
    mul_inv_eq_one.mp (ker _ (by rw [map_mul,map_inv,h,mul_inv_cancel]))
  refine ⟨⟨K,inferInstance,t.val,ti,nt,α,?_,i,inj,?_,form⟩⟩
  · intro x
    have h := act (.ofAdd 1) x
    change (α (.ofAdd ((1 : ℤ) : ZMod σ.p)) x).val = t.val^(1:ℤ)*x.val*(t.val^(1:ℤ))⁻¹ at h
    rwa [Int.cast_one,zpow_one] at h
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    rw [form]
    obtain ⟨y,_,hy⟩ := v.left.property
    exact E.mul_mem (hy ▸ y.property) (E.zpow_mem t.property _)
  intro x hx
  let z : E := ⟨x,hx⟩
  have m : x*(t.val^r z)⁻¹ ∈ K := by
    refine ⟨z*(t^r z)⁻¹,MonoidHom.mem_ker.mpr ?_,rfl⟩
    rw [map_mul,map_inv,map_zpow,hr,mul_inv_cancel]
  refine ⟨⟨⟨_,m⟩,.ofAdd (r z)⟩,?_⟩
  change x*(t.val^r z)⁻¹*t.val^r z = x
  group

end Engel.NC
