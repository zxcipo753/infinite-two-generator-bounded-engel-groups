module

public import Engel.Pair

@[expose] public section

namespace Engel.NC
open Subgroup SemidirectProduct

variable (s : Size) {K : Type} [Group K] (α : Cp s →* MulAut K)

theorem pair_embeds (F : Subgroup (PairE s α)) [Finite F] : Set.InjOn (pairMap s α) F := by
  obtain ⟨g,i,h⟩ := locate s α F
  have aux (x y : PairE s α) (hx : x.right ∈ (Factors.inc (C := Cp s) i).range)
      (hy : y.right ∈ (Factors.inc (C := Cp s) i).range)
      (e : pairMap s α x = pairMap s α y) : x = y := by
    apply SemidirectProduct.ext
    · exact congrArg (fun z : PairQ s α => z.left) e
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    have he : fill s x.right = fill s y.right := congrArg SemidirectProduct.right e
    rw [← ha,← hb,fill_inc,fill_inc] at he
    have eq := congrArg (degree s) he
    rw [degree_port,degree_port] at eq
    rw [← ha,← hb,eq]
  intro x hx y hy e
  apply (MulAut.conj g).injective
  exact aux _ _ (h x hx) (h y hy) (by simp only [MulAut.conj_apply,map_mul,e])

/-- Lemma 3.5, pair case. One lift realizes all matched pairs, with
no assumption that the given conjugator itself lifts to this element. -/
theorem pair_transport (F H : Subgroup (PairE s α)) [Finite F] [Finite H] (q : PairQ s α) :
    ∃ g : PairE s α, ∀ x ∈ F, ∀ y ∈ H,
      q * pairMap s α x * q⁻¹ = pairMap s α y → g*x*g⁻¹ = y := by
  obtain ⟨a,i,ha⟩ := locate s α F
  obtain ⟨b,j,hb⟩ := locate s α H
  let f := pairMap s α
  obtain ⟨u,hu⟩ := standard_lift s α (f b * q * (f a)⁻¹) i j
  refine ⟨b⁻¹*u*a,fun x hx y hy h => ?_⟩
  have he : f b * q * (f a)⁻¹ * f (a*x*a⁻¹) =
      f (b*y*b⁻¹) * (f b * q * (f a)⁻¹) := by
    change q * f x * q⁻¹ = f y at h
    rw [map_mul,map_mul,map_mul,map_mul,map_inv,map_inv,← h]
    group
  have eq := hu _ _ (ha _ hx) (hb _ hy) he
  calc
    _ = b⁻¹ * (u * (a*x*a⁻¹)) * u⁻¹ * b := by group
    _ = y := by rw [eq]; group

abbrev Cyclic := Multiplicative ℤ

def reduce : Cyclic →* Cp s where
  toFun x := .ofAdd (x.toAdd : ZMod s.p)
  map_one' := by change Multiplicative.ofAdd ((0 : ℤ) : ZMod s.p) = 1; rw [Int.cast_zero]; rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact Int.cast_add _ _

abbrev AxialE := SemidirectProduct K Cyclic (α.comp (reduce s))
abbrev AxialQ := SemidirectProduct K (Cp s) α

def axialMap : AxialE s α →* AxialQ s α :=
  SemidirectProduct.map (MonoidHom.id K) (reduce s) (fun _ => rfl)

theorem axial_onto : Function.Surjective (axialMap s α) := by
  rintro ⟨k,z⟩
  obtain ⟨w,hw⟩ := ZMod.intCast_surjective z.toAdd
  refine ⟨⟨k,Multiplicative.ofAdd w⟩,SemidirectProduct.ext rfl ?_⟩
  exact Multiplicative.toAdd.injective hw

theorem axial_kernel (x : AxialE s α) (hx : IsOfFinOrder x) : x.right = 1 := by
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  have e := congrArg (rightHom : AxialE s α →* Cyclic) h
  rw [map_pow,map_one] at e
  have he := congrArg Multiplicative.toAdd e
  rw [toAdd_pow,nsmul_eq_mul] at he
  exact Multiplicative.toAdd.injective
    ((mul_eq_zero.mp he).resolve_left (Int.ofNat_ne_zero.mpr hn.ne'))

theorem axial_injective {x y : AxialE s α} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (h : axialMap s α x = axialMap s α y) : x = y :=
  SemidirectProduct.ext (congrArg (fun z : AxialQ s α => z.left) h)
    ((axial_kernel s α x hx).trans (axial_kernel s α y hy).symm)

theorem order_map {G H : Type} [Group G] [Group H] (f : G →* H) {x : G}
    (h : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,e,map_one]⟩

theorem finite_order {G : Type} [Group G] (F : Subgroup G) [Finite F]
    (x : G) (hx : x ∈ F) : IsOfFinOrder x :=
  order_map F.subtype (isOfFinOrder_of_finite (⟨x,hx⟩ : F))

theorem axial_embeds (F : Subgroup (AxialE s α)) [Finite F] : Set.InjOn (axialMap s α) F :=
  fun x hx y hy => axial_injective s α (finite_order F x hx) (finite_order F y hy)

/-- Lemma 3.5, axial case. Every lift of q suffices. -/
theorem axial_transport (F H : Subgroup (AxialE s α)) [Finite F] [Finite H] (q : AxialQ s α) :
    ∃ g : AxialE s α, ∀ x ∈ F, ∀ y ∈ H,
      q * axialMap s α x * q⁻¹ = axialMap s α y → g*x*g⁻¹ = y := by
  obtain ⟨g,rfl⟩ := axial_onto s α q
  refine ⟨g,fun x hx y hy h => axial_injective s α ?_ (finite_order H y hy) ?_⟩
  · exact order_map (MulAut.conj g).toMonoidHom (finite_order F x hx)
  rwa [map_mul,map_mul,map_inv]

/-- The equal-image formulation follows by taking q equal to one.
The same conjugator gives subgroup equality and the marked identification. -/
theorem equal_image {E Q : Type} [Group E] [Group Q] (f : E →* Q) (F H : Subgroup E)
    (h : F.map f = H.map f)
    (lift : ∃ g, ∀ x ∈ F, ∀ y ∈ H, (1 : Q) * f x * 1⁻¹ = f y → g*x*g⁻¹ = y) :
    ∃ g, F.map (MulAut.conj g).toMonoidHom = H ∧ ∀ x ∈ F, ∀ y ∈ H, f x = f y → g*x*g⁻¹ = y := by
  simp only [one_mul,inv_one,mul_one] at lift
  obtain ⟨g,hg⟩ := lift
  refine ⟨g,le_antisymm ?_ ?_,hg⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,e⟩ := (show f x ∈ H.map f by rw [← h]; exact mem_map_of_mem f hx)
    change g*x*g⁻¹ ∈ H
    rwa [hg _ hx _ hy e.symm]
  intro y hy
  obtain ⟨x,hx,e⟩ := (show f y ∈ F.map f by rw [h]; exact mem_map_of_mem f hy)
  exact ⟨x,hx,hg _ hx _ hy e⟩

end Engel.NC
