module

public import Engel.LocalLifts
public import Engel.Aligned

@[expose] public section

namespace Engel
open Subgroup

theorem ApexEmbedding.local_iff {H G E Q : Type} [Group H] [Group G] [Group E] [Group Q]
    {f : H →* G} {π : E →* Q} (c : ApexEmbedding f π) (j : Q →* G) (hj : Function.Injective j)
    (comm : ∀ x, f (c.inc x) = j (π x)) (T : Set Q) :
    LocalOld f c.inc.range (j '' T) ↔ Old π T := by
  constructor
  · rintro ⟨B,sub,fin,h⟩
    refine ⟨B.comap c.inc,Finite.of_injective
      (fun x : B.comap c.inc => (⟨c.inc x.val,x.property⟩ : B))
      (fun _ _ he => Subtype.ext (c.inj (congrArg Subtype.val he))),fun x hx => ?_⟩
    obtain ⟨y,hy,e⟩ := h (Set.mem_image_of_mem j hx)
    obtain ⟨z,rfl⟩ := sub hy
    exact ⟨z,hy,hj ((comm z).symm.trans e)⟩
  rintro ⟨B,fin,h⟩
  refine ⟨B.map c.inc,map_le_range _ _,((Set.finite_coe_iff.mp fin).image _).to_subtype,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,rfl⟩ := h hx
  exact ⟨_,mem_map_of_mem _ hz,comm z⟩

namespace NC
open Factors SemidirectProduct
variable (s : Size) {K : Type} [Group K] (α : Cp s →* MulAut K)

theorem axial_designated [Finite K] (T : Set (AxialQ s α)) :
    Old (axialMap s α) T ↔ ∀ x ∈ T, x.right = 1 := by
  constructor
  · rintro ⟨B,hb,sub⟩ x hx
    obtain ⟨a,ha,rfl⟩ := sub hx
    change reduce s a.right = 1
    rw [axial_kernel s α _ (finite_order B _ ha),map_one]
  let L := (rightHom : AxialE s α →* Cyclic).ker
  have fin : Finite L := Finite.of_injective (fun x : L => x.val.left) (by
    intro x y h
    exact Subtype.ext (SemidirectProduct.ext h
      ((show x.val.right = 1 from x.property).trans (show y.val.right = 1 from y.property).symm)))
  intro h
  exact ⟨L,fin,fun x hx => ⟨⟨x.left,1⟩,rfl,SemidirectProduct.ext rfl
    ((map_one (reduce s)).trans (h x hx).symm)⟩⟩

theorem pair_designated [Finite K] (T : Set (PairQ s α)) :
    Old (pairMap s α) T ↔ ∃ x, AxisGen s x ∧ ∀ u ∈ T, u.right ∈ zpowers x := by
  constructor
  · rintro ⟨B,hb,sub⟩
    obtain ⟨g,i,hg⟩ := locate s α B
    let t := fill s g.right
    refine ⟨t⁻¹ * gen s i * (t⁻¹)⁻¹,⟨i,t⁻¹,rfl⟩,fun u hu => ?_⟩
    obtain ⟨a,ha,rfl⟩ := sub hu
    obtain ⟨b,e⟩ := hg _ ha
    have h : gen s i ^ b.toAdd.val = t * fill s a.right * t⁻¹ := by
      change port s i b = _
      rw [← fill_inc,e]
      change fill s (g.right * a.right * g.right⁻¹) = _
      rw [map_mul,map_mul,map_inv]
    have k := npow_mem_zpowers (t⁻¹ * gen s i * (t⁻¹)⁻¹) b.toAdd.val
    rw [conj_pow,h,show t⁻¹ * (t * fill s a.right * t⁻¹) * (t⁻¹)⁻¹ = fill s a.right by group] at k
    exact k
  rintro ⟨x,⟨i,t,rfl⟩,h⟩
  let B := (inc (C := Cp s) i).range
  have : Finite B := (Set.finite_range (inc (C := Cp s) i)).to_subtype
  let L := B.comap (rightHom : PairE s α →* PairFree s)
  have fin : Finite L := Finite.of_injective
    (fun x : L => (x.val.left,(⟨x.val.right,x.property⟩ : B)))
    (fun _ _ he => Subtype.ext (SemidirectProduct.ext (congrArg Prod.fst he)
      (congrArg (fun q : K × B => q.2.val) he)))
  let g : PairQ s α := ⟨1,t⁻¹⟩
  apply old_conj (pair_onto s α) (S := L.map (pairMap s α)) ⟨L,fin,Set.Subset.rfl⟩ g
  intro y hy
  obtain ⟨n,hn⟩ := nat_power s (h _ hy)
  let b : Cp s := .ofAdd 1
  refine ⟨⟨(g*y*g⁻¹).left,inc i (b^n)⟩,⟨_,rfl⟩,SemidirectProduct.ext rfl ?_⟩
  change fill s (inc i (b^n)) = t⁻¹ * y.right * (t⁻¹)⁻¹
  rw [map_pow,map_pow,show fill s (inc i b) = gen s i from fill_gen s i,← hn,
    conj_pow]
  group

end NC
end Engel
