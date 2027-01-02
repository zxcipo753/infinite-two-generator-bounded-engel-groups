module

public import Engel.Diagonal
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public section

/-! The finite residual and its simple quotient. The sole external group-theoretic
input here is stated explicitly as the finitely generated case of Wilson's theorem. -/
namespace Engel
open Subgroup

variable (G : Type) [Group G]

def residual : Subgroup G where
  carrier := {x | ∀ N : Subgroup G, N.Normal → N.FiniteIndex → x ∈ N}
  one_mem' := fun N _ _ => N.one_mem
  mul_mem' := fun ha hb N hn hi => N.mul_mem (ha N hn hi) (hb N hn hi)
  inv_mem' := fun ha N hn hi => N.inv_mem (ha N hn hi)

instance residual_normal : (residual G).Normal where
  conj_mem := fun _ hx g N hn hi => hn.conj_mem _ (hx N hn hi) g

theorem residual_quotient : Group.ResiduallyFinite (G ⧸ residual G) := by
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro x hx
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective _ x
  have ha : ¬ ∀ N : Subgroup G, N.Normal → N.FiniteIndex → a ∈ N :=
    fun h => hx ((QuotientGroup.eq_one_iff _).mpr h)
  push Not at ha
  obtain ⟨N,hn,hi,ha⟩ := ha
  let f := QuotientGroup.lift (residual G) (QuotientGroup.mk' N)
    (fun y hy => (QuotientGroup.eq_one_iff _).mpr (hy N hn hi))
  exact ⟨G ⧸ N, inferInstance, inferInstance, f, fun h => ha ((QuotientGroup.eq_one_iff _).mp h)⟩

theorem residual_rigid [(residual G).FiniteIndex] (L : Subgroup (residual G))
    [L.FiniteIndex] : L = ⊤ := by
  let D := L.map (residual G).subtype
  have : D.FiniteIndex := by
    rw [finiteIndex_iff, index_map_subtype]
    exact mul_ne_zero FiniteIndex.index_ne_zero FiniteIndex.index_ne_zero
  apply eq_top_iff.mpr
  intro x _
  have hx : x.val ∈ D := D.normalCore_le (x.property D.normalCore inferInstance inferInstance)
  obtain ⟨y,hy,he⟩ := hx
  exact (Subtype.ext he : y = x) ▸ hy

/-- Directed union over a chain cannot exhaust a finitely generated group
without one member already containing every generator. -/
theorem proper_chain [Group.FG G] (C : Set (Subgroup G)) (hn : C.Nonempty)
    (hc : IsChain (· ≤ ·) C) (hp : ∀ N ∈ C, N ≠ ⊤) : sSup C ≠ ⊤ := by
  intro he
  have hd := hc.directedOn
  have cover (s : Set G) (hs : s.Finite) : ∃ N ∈ C, s ⊆ N := by
    induction s, hs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨N,hN⟩ := hn
      exact ⟨N,hN,Set.empty_subset _⟩
    | @insert a s _ _ ih =>
      obtain ⟨N,hN,hs⟩ := ih
      obtain ⟨M,hM,ha⟩ := (mem_sSup_of_directedOn hn hd).mp (show a ∈ sSup C by rw [he]; trivial)
      obtain ⟨K,hK,h₁,h₂⟩ := hd N hN M hM
      exact ⟨K,hK,Set.insert_subset (h₂ ha) (fun _ hg => h₁ (hs hg))⟩
  obtain ⟨s,hg,hs⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨N,hN,h⟩ := cover s hs
  exact hp N hN (eq_top_iff.mpr (by rw [← hg, closure_le]; exact h))

theorem simple_quotient [Group.FG G] [Nontrivial G] :
    ∃ N : Subgroup G, ∃ _ : N.Normal, IsSimpleGroup (G ⧸ N) := by
  let S := {N : Subgroup G | N.Normal ∧ N ≠ ⊤}
  have chain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ M ∈ S, ∀ z ∈ C, z ≤ M := by
    intro C hC hc y hy
    have hn : C.Nonempty := ⟨y,hy⟩
    refine ⟨sSup C, ⟨⟨?_⟩, proper_chain G C hn hc (fun N hN => (hC hN).2)⟩,
      fun _ h => le_sSup h⟩
    intro a ha g
    obtain ⟨M,hM,ha⟩ := (mem_sSup_of_directedOn hn hc.directedOn).mp ha
    exact le_sSup hM ((hC hM).1.conj_mem _ ha g)
  obtain ⟨N,_,hN,hmax⟩ := zorn_le_nonempty₀ S chain ⊥ ⟨inferInstance, bot_ne_top⟩
  have hn : N.Normal := hN.1
  let q := QuotientGroup.mk' N
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hb : comap q ⊥ = N := QuotientGroup.ker_mk' N
  have hnt : Nontrivial (G ⧸ N) := by
    by_contra! h
    exact hN.2 (by rw [← hb, Subsingleton.elim (⊥ : Subgroup (G ⧸ N)) ⊤, comap_top])
  refine ⟨N,hn,⟨?_⟩⟩
  intro L hL
  by_cases ht : L = ⊤
  · exact Or.inr ht
  have hn' : L.comap q ≠ ⊤ := fun h => ht (comap_injective hq (h.trans (comap_top q).symm))
  have hle : N ≤ L.comap q := hb.ge.trans (comap_mono bot_le)
  exact Or.inl (comap_injective hq ((le_antisymm (hmax ⟨inferInstance,hn'⟩ hle) hle).trans hb.symm))

def WilsonFG (k : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Group.FG H] [Group.ResiduallyFinite H], Law k H → Group.IsNilpotent H

def SimpleSection (G : Type) [Group G] (k p : ℕ) : Prop :=
  ∃ (N : Subgroup (residual G)) (_ : N.Normal),
    Infinite ((residual G) ⧸ N) ∧ Group.FG ((residual G) ⧸ N) ∧
    IsSimpleGroup ((residual G) ⧸ N) ∧ ¬ IsMulCommutative ((residual G) ⧸ N) ∧
    Law k ((residual G) ⧸ N) ∧ Monoid.exponent ((residual G) ⧸ N) = p

theorem simple_section [Group.FG G] [Infinite G] {p k : ℕ} (hp : p.Prime)
    (powG : ∀ x : G, x ^ p = 1) (lawG : Law k G) (wilson : WilsonFG k) :
    SimpleSection G k p := by
  have hq := QuotientGroup.mk'_surjective (residual G)
  have : Group.ResiduallyFinite (G ⧸ residual G) := residual_quotient G
  have : Group.IsNilpotent (G ⧸ residual G) := wilson _ (push_law _ hq lawG)
  have hi : (residual G).FiniteIndex := finiteIndex_iff_finite_quotient.mpr
    (nil_finite _ hp.pos inferInstance (push_power _ hq powG))
  have : Infinite (residual G) :=
    ⟨fun h => (inferInstance : Infinite G).not_finite
      ((finite_iff_finite_and_finiteIndex _).mpr ⟨h,hi⟩)⟩
  obtain ⟨N,hn,hs⟩ := simple_quotient (residual G)
  have hInf : Infinite (residual G ⧸ N) := by
    constructor
    intro hf
    have : N.FiniteIndex := finiteIndex_iff_finite_quotient.mpr hf
    obtain ⟨x,hx⟩ := exists_ne (1 : residual G ⧸ N)
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N x
    exact hx ((QuotientGroup.eq_one_iff _).mpr (by rw [residual_rigid G N]; trivial))
  have hpow : ∀ x : residual G ⧸ N, x^p = 1 :=
    push_power _ (QuotientGroup.mk'_surjective N) (fun x => Subtype.ext (powG x))
  refine ⟨N,hn,hInf,inferInstance,hs,?_,?_,exact_exponent hp hpow⟩
  · intro hc
    have : Group.IsNilpotent (residual G ⧸ N) :=
      nilpotent_iff_lowerCentralSeries.mpr ⟨1, lowerCentralSeries_one_eq_bot_iff.mpr hc⟩
    exact hInf.not_finite (nil_finite _ hp.pos inferInstance hpow)
  · apply push_law _ (QuotientGroup.mk'_surjective N)
    intro x y
    apply (residual G).subtype_injective
    rw [map_e, lawG, map_one]

end Engel
