module

public import Engel.MarkedLimit
public import Mathlib.GroupTheory.FinitelyPresentedGroup

@[expose] public section

namespace Engel
open Filter Subgroup

variable {G H M : Type} [Group G] [Group H] [Group M]

theorem lift_words {α : Type} (f : FreeGroup α →* G) (q : H →* G)
    (h : f.range ≤ q.range) : ∃ u : FreeGroup α →* H, q.comp u = f := by
  choose a ha using fun i => h (show f (FreeGroup.of i) ∈ f.range from ⟨_,rfl⟩)
  refine ⟨FreeGroup.lift a, FreeGroup.ext_hom _ _ fun i => ?_⟩
  rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,ha]

theorem factor {T : Type} [Group T] (q : T →* G) (hq : Function.Surjective q)
    (f : T →* H) (le : q.ker ≤ f.ker) : ∃ u : G →* H, u.comp q = f := by
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  refine ⟨(QuotientGroup.lift q.ker f le).comp e.symm.toMonoidHom, MonoidHom.ext fun x => ?_⟩
  change QuotientGroup.lift q.ker f le (e.symm (e (QuotientGroup.mk x))) = _
  rw [e.symm_apply_apply]
  rfl

theorem cover_eventually [Group.IsFinitelyPresented M] {ι : Type}
    (l : Filter ι) {Y : ι → Type} [∀ i, Group (Y i)]
    (π : ∀ i, Words →* Y i) (onto : ∀ i, Function.Surjective (π i))
    (q : Words →* G) (hq : Function.Surjective q)
    (kills : ∀ x, q x = 1 → ∀ᶠ i in l, π i x = 1)
    (f : M →* G) (hf : Function.Surjective f) :
    ∀ᶠ i in l, ∃ u : M →* Y i, Function.Surjective u := by
  obtain ⟨n,t,ht,R,hR,hker⟩ := (inferInstance : Group.IsFinitelyPresented M).out
  obtain ⟨a,ha⟩ := lift_words (f.comp t) q (by rw [MonoidHom.range_eq_top.mpr hq]; exact le_top)
  obtain ⟨b,hb⟩ := lift_words q (f.comp t)
    (by rw [MonoidHom.range_eq_top.mpr (show Function.Surjective (f.comp t) from hf.comp ht)]; exact le_top)
  have : Finite R := hR.to_subtype
  have rel : ∀ᶠ i in l, ∀ x : R, π i (a x.val) = 1 := by
    apply eventually_all.mpr
    intro x
    apply kills
    have hx : t x.val = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [← hker]
      exact subset_normalClosure x.property
    rw [← MonoidHom.comp_apply, ha,MonoidHom.comp_apply,hx,map_one]
  have gen : ∀ᶠ i in l, ∀ j : Bool, π i (a (b (FreeGroup.of j))) = π i (FreeGroup.of j) := by
    apply eventually_all.mpr
    intro j
    let x : Words := FreeGroup.of j
    have h : q (a (b x) * x⁻¹) = 1 := by
      rw [map_mul,map_inv,mul_inv_eq_one,← MonoidHom.comp_apply,ha,← MonoidHom.comp_apply,hb]
    simpa only [map_mul,map_inv,mul_inv_eq_one] using kills _ h
  filter_upwards [rel,gen] with i hr hg
  obtain ⟨u,hu⟩ := factor t ht ((π i).comp a) (by
    rw [← hker]
    exact normalClosure_le_normal fun x hx => hr ⟨x,hx⟩)
  have eq : (u.comp t).comp b = π i := by rw [hu]; exact FreeGroup.ext_hom _ _ hg
  refine ⟨u,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := onto i y
  exact ⟨t (b x),DFunLike.congr_fun eq x⟩

theorem stage_cover [Group.IsFinitelyPresented M] {d : Scales} {p b : ℕ}
    (s : MarkedSequence d p b) (f : M →* s.Limit) (hf : Function.Surjective f) :
    ∀ᶠ i in atTop, ∃ u : M →* (s.Y i).G, Function.Surjective u :=
  cover_eventually atTop s.π s.onto (QuotientGroup.mk' s.kernel)
    (QuotientGroup.mk'_surjective _) (fun _ eq => (QuotientGroup.eq_one_iff _).mp eq) f hf

theorem diagonal_cover [Group.IsFinitelyPresented M] {k : ℕ}
    (f : M →* Diagonal k) (hf : Function.Surjective f) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∃ u : M →* B k p, Function.Surjective u := by
  let l := (atTop : Filter ℕ) ⊓ Filter.principal {p | p.Prime}
  exact eventually_inf_principal.mp (cover_eventually l
    (fun p => PresentedGroup.mk (rels k p)) (fun _ => PresentedGroup.mk_surjective _)
    (QuotientGroup.mk' (tailKernel k)) (QuotientGroup.mk'_surjective _)
    (fun _ eq => eventually_inf_principal.mpr ((QuotientGroup.eq_one_iff _).mp eq)) f hf)

theorem free_upstairs (q : M →* G) (hq : Function.Surjective q)
    (j : Words →* G) (hj : Function.Injective j) :
    ∃ v : Words →* M, Function.Injective v := by
  obtain ⟨v,hv⟩ := lift_words j q (by rw [MonoidHom.range_eq_top.mpr hq]; exact le_top)
  exact ⟨v,fun x y eq => hj (by rw [← hv, MonoidHom.comp_apply,MonoidHom.comp_apply,eq])⟩

/-- The final deduction of Section 11.3 under the normal subgroup
extension property supplied by the external hyperbolic group theorem. -/
theorem kernel_quotient (K : Subgroup M) [K.Normal] (φ : M →* G)
    (j : FreeGroup ℕ →* G) (inside : j.range ≤ K.map φ)
    (extend : ∀ U : Subgroup (FreeGroup ℕ), U.Normal →
      ∃ N : Subgroup G, N.Normal ∧ N.comap j = U)
    (C : Type) [Group C] [Countable C] :
    ∃ L : Subgroup M, ∃ _ : L.Normal, L ≤ K ∧
      ∃ v : C →* K ⧸ (L.subgroupOf K), Function.Injective v := by
  obtain ⟨a,ha⟩ := exists_surjective_nat C
  let q := FreeGroup.lift a
  have hq : Function.Surjective q := FreeGroup.lift_surjective_of_surjective ha
  obtain ⟨N,hn,e⟩ := extend q.ker inferInstance
  obtain ⟨u,hu⟩ := lift_words j (φ.comp K.subtype) (by rw [MonoidHom.range_comp,range_subtype]; exact inside)
  let L := K ⊓ N.comap φ
  have : L.Normal := inferInstanceAs (K ⊓ N.comap φ : Subgroup M).Normal
  let r := (QuotientGroup.mk' (L.subgroupOf K)).comp u
  have eq : r.ker = q.ker := by
    rw [← e,← hu]
    ext w
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff]
    exact ⟨fun h => h.2,fun h => ⟨(u w).property,h⟩⟩
  obtain ⟨v,hv⟩ := factor q hq r eq.ge
  refine ⟨L,inferInstance,inf_le_left,v,?_⟩
  intro x y
  obtain ⟨w,rfl⟩ := hq x
  obtain ⟨z,rfl⟩ := hq y
  intro h
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← MonoidHom.mem_ker,← eq,MonoidHom.mem_ker,← hv]
  rw [MonoidHom.comp_apply,map_mul,map_inv,map_mul,map_inv,h,mul_inv_cancel]

end Engel
