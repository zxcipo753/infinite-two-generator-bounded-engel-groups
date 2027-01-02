module

public import Engel.String
public import Engel.Transport
public import Engel.Elementary

@[expose] public section

namespace Engel
open Subgroup

namespace Exterior
variable {Y Z : Stage} {s U : ℝ} {f : Y.G →* Z.G}
variable (C : Exterior Y Z f s U)

/-- A finite subgroup upstairs has a common centre with exterior
projection. Only the upper displacement at one point is needed. -/
def Centers : Prop := ∀ F : Subgroup Y.G, Finite F → ∃ v : C.V,
  C.exterior (C.project v) ∧ ∀ g ∈ F, dist v (g • v) ≤ 2*s

/-- The marked identification required at an exterior point for old
generators in Proposition 6.2. Restricting the marking to those generators
that have small lifts makes it unnecessary to name the generated subgroup. -/
def SmallMark : Prop := ∀ v : C.V, C.exterior (C.project v) →
  ∀ F : Subgroup Y.G, Finite F → ∃ t : Y.G,
    ∀ x ∈ F, ∀ y, f x = f y → dist v (y • v) ≤ 2*s → t*x*t⁻¹ = y

theorem embeds (hs : 0 < s) (centers : C.Centers) (F : Subgroup Y.G) (hF : Finite F) :
    Set.InjOn f F := by
  obtain ⟨v,hv,h⟩ := centers F hF
  intro x hx y hy e
  by_contra hn
  have a := C.separation v hv (x⁻¹*y) (by rw [map_mul,map_inv,e,inv_mul_cancel])
    (fun eq => hn (inv_mul_eq_one.mp eq))
  rw [← C.iso x,← mul_smul,mul_inv_cancel_left] at a
  linarith [dist_triangle (x • v) v (y • v),dist_comm v (x • v),h _ hx,h _ hy]

/-- All marked conjugations, including the intersection version in Step.
The given conjugator downstairs need not be the image of the resulting one. -/
theorem marked (centers : C.Centers) (mark : C.SmallMark) (F H : Subgroup Y.G)
    (hF : Finite F) (hH : Finite H) (q : Z.G) :
    ∃ t : Y.G, ∀ x ∈ F, ∀ y ∈ H, q*f x*q⁻¹ = f y → t*x*t⁻¹ = y := by
  obtain ⟨v,hv,b⟩ := centers H hH
  obtain ⟨g,rfl⟩ := C.epi q
  let A := F.map (MulAut.conj g).toMonoidHom
  have hf : Finite A := ((Set.finite_coe_iff.mp hF).image _).to_subtype
  obtain ⟨t,ht⟩ := mark v hv A hf
  refine ⟨t*g,fun x hx y hy he => ?_⟩
  have h := ht (g*x*g⁻¹) (mem_map_of_mem (MulAut.conj g).toMonoidHom hx)
    y (by rw [map_mul,map_mul,map_inv,he]) (b y hy)
  rw [show t*g*x*(t*g)⁻¹ = t*(g*x*g⁻¹)*t⁻¹ by group,h]

theorem singleton (mark : C.SmallMark) : C.SingletonMark := by
  intro v hv g h hg e hm
  have hf : Finite (zpowers g) := Nat.finite_of_card_ne_zero
    (by rw [Nat.card_zpowers]; exact hg.orderOf_pos.ne')
  obtain ⟨t,ht⟩ := mark v hv _ hf
  exact isConj_iff.mpr ⟨t,ht _ (mem_zpowers _) _ e hm⟩

/-- If an entire finite subgroup moves a single exterior point by at
most 8s, the preferred lifts form an isomorphic finite subgroup.
This does not presume oldness. -/
theorem lift_finite (hs : 0 < s) (v : C.V) (hv : C.exterior (C.project v))
    (F : Subgroup Z.G) [Finite F] (h : ∀ g ∈ F, Z.disp g (C.project v) ≤ 8*s) :
    ∃ l : F →* Y.G, Function.Injective l ∧ (∀ g, f (l g) = g.val) ∧
      (∀ g, dist v (l g • v) = Z.disp g.val (C.project v)) ∧ Old f F := by
  choose l hl he using fun g : F => C.small v hv g.val (h _ g.property)
  have short (x : F) : dist v (l x • v) ≤ 8*s := (he x).trans_le (h _ x.property)
  have agree (g : Y.G) (x : F) (e : f g = x.val) (small : dist v (g • v) ≤ 16*s) :
      l x = g := by
    by_contra hn
    have a := C.separation v hv ((l x)⁻¹*g)
      (by rw [map_mul,map_inv,e,hl,inv_mul_cancel]) (fun eq => hn (inv_mul_eq_one.mp eq))
    rw [← C.iso (l x),← mul_smul,mul_inv_cancel_left] at a
    linarith [dist_triangle (l x • v) v (g • v),dist_comm v (l x • v),short x]
  let L : F →* Y.G := {
    toFun := l
    map_one' := agree 1 1 (map_one _) (by rw [one_smul,dist_self]; linarith)
    map_mul' := fun x y => agree _ _ (by rw [map_mul,hl,hl]; rfl) (by
      rw [mul_smul]
      linarith [dist_triangle v (l x • v) (l x • l y • v),C.iso (l x) v (l y • v),short x,short y]) }
  refine ⟨L,?_,hl,he,L.range,(Set.finite_range L).to_subtype,?_⟩
  · intro x y e
    exact Subtype.ext ((hl x).symm.trans ((congrArg f e).trans (hl y)))
  intro g hg
  exact ⟨_,⟨⟨g,hg⟩,rfl⟩,hl ⟨g,hg⟩⟩

end Exterior

/-- The final non-elementarity argument in Section 6.3, once the
quotient apices and the old subgroup classification have been obtained. -/
theorem two_apices {H G T : Type} [Group H] [Group G] [Nontrivial T]
    (f : H →* G) (Q : T → Subgroup G) (fin : ∀ v, Finite (Q v))
    (new_at : ∀ v, ∃ g ∈ Q v, ¬ Old f {g})
    (classify : ∀ F : Subgroup G, Finite F → ¬ Old f F → ∃ v, F ≤ Q v)
    (unique : ∀ g, ¬ Old f {g} → ∀ v w, g ∈ Q v → g ∈ Q w → v = w)
    (tors : Group.IsVirtuallyCyclic G → ∃ K : Subgroup G, Finite K ∧
      ∀ u, IsOfFinOrder u → u ∈ K) : ¬ Group.IsVirtuallyCyclic G := by
  intro vc
  obtain ⟨K,hK,sub⟩ := tors vc
  have h (v : T) : ∃ g ∈ Q v, ¬ Old f {g} ∧ g ∈ K := by
    obtain ⟨g,hg,hn⟩ := new_at v
    have := fin v
    exact ⟨g,hg,hn,sub g (NC.finite_order _ _ hg)⟩
  obtain ⟨v,w,ne⟩ := exists_pair_ne T
  obtain ⟨g,hg,ng,kg⟩ := h v
  obtain ⟨a,ha,na,ka⟩ := h w
  have nk : ¬ Old f K := by
    rintro ⟨F,hF,le⟩
    exact ng ⟨F,hF,Set.singleton_subset_iff.mpr (le kg)⟩
  obtain ⟨t,ht⟩ := classify K hK nk
  exact ne ((unique g ng v t hg (ht kg)).trans (unique a na t w (ht ka) ha))

end Engel
