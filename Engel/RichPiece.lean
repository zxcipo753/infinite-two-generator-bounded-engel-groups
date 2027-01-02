module

public import Engel.PairKernel
public import Engel.EngelGroups

@[expose] public section

namespace Engel
open Subgroup NC Bounds Cone Stage

theorem small_axial {G K : Type} [Group G] [Group K] [Finite K]
    {r : Size} (α : Cp r →* MulAut K) (i : AxialE r α →* G)
    (inj : Function.Injective i) {A : Set G} (sub : closure A ≤ i.range)
    (tors : ∀ g ∈ A, IsOfFinOrder g) : Finite (closure A) := by
  let π : AxialE r α →* Cyclic := SemidirectProduct.rightHom
  have le : closure A ≤ π.ker.map i := by
    rw [closure_le]
    intro g hg
    obtain ⟨x,rfl⟩ := sub (subset_closure hg)
    obtain ⟨n,hn,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp (tors _ hg)
    have fin := isOfFinOrder_iff_pow_eq_one.mpr
      (show ∃ n > 0, x^n = 1 from ⟨n,hn,inj (by rw [map_pow,eq,map_one])⟩)
    exact ⟨x,axial_kernel r α x fin,rfl⟩
  have : Finite π.ker := by
    apply Finite.of_injective (fun x : π.ker => x.val.left)
    intro x y h
    exact Subtype.ext (SemidirectProduct.ext h
      ((show π x.val = 1 from x.property).trans (show π y.val = 1 from y.property).symm))
  exact ((Set.finite_coe_iff.mp this).image i |>.subset le).to_subtype

theorem big_prime {r : Size} (cls : r.c = c F) : 21 < r.p :=
  lt_of_le_of_lt (by rw [cls]; exact (show 21 ≤ 10^2 by decide).trans (tiny F radius.1 2 (by decide)))
    r.bound

theorem PositiveStage.rich_pair {r : Size} (T : PositiveStage F (blocks F) r)
    (cls : r.c = c F) (hp : P F < r.p) {a b : T.Y.G}
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (lo : unitLength F ≤ T.Y.energy a b) (hi : T.Y.energy a b ≤ 3*unitLength F) :
    Rich T.Y.G := by
  obtain ⟨C,small,o⟩ := T.selected_family cls hp rounded_scale (T.pair_geometry cls) scales rfl rfl
  obtain ⟨N,h,eqv⟩ := Family.choose_kernels o.models
  let Q := Family.reassign h
  obtain ⟨V₀,sub⟩ := o.pairs a b ha hb lo hi
  obtain ⟨K,fin,α,_,_,_,kind⟩ := h.models o.models V₀
  rcases kind with ⟨i,inj,im,_⟩|⟨i,_,inj,im,e,_⟩
  · obtain ⟨x,y,l,t,bridge⟩ := choose_bridge (u := F) T.geom ha hb lo
    obtain ⟨f,hf,_,_,e⟩ := bridge.free_product T.geom (pair_data T.retained)
    have incl : T.Y.pairSpan (m F) a b ≤ i.range := im.symm ▸ sub
    have tors (g) (hg : g ∈ ({a,W a b (m F)} : Set T.Y.G)) : IsOfFinOrder g := by
      rcases hg with rfl|hg
      · exact ha
      rw [Set.mem_singleton_iff.mp hg]
      cases m F with
      | zero => exact hb
      | succ j => exact order_map (MulAut.conj (W a b j)).toMonoidHom ha
    have sf : Finite (T.Y.pairSpan (m F) a b) := small_axial (A := {a,W a b (m F)}) α i inj incl tors
    rw [← e] at sf
    have inf := Lamps.faithful (big_prime cls) (m := 2) (by decide) (by decide)
    have it : Function.Injective (f.rangeRestrict ∘ Lamps.alphabet r 2 ∘ FreeGroup.of) :=
      (show Function.Injective f.rangeRestrict from
        fun _ _ p => hf (congrArg Subtype.val p)).comp (inf.comp FreeGroup.of_injective)
    exact False.elim ((inferInstance : Infinite ℕ).not_finite (Finite.of_injective _ it))
  exact Family.rich_pair (P := Q) (big_prime cls) eqv (small_upstairs _ _ C T.geom small)
    V₀ α i inj im e

end Engel
