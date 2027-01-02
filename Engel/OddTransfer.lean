module

public import Engel.ElementaryClass

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G]

/-- Only the order of the acting torsion element enters the conjugation argument. -/
theorem odd_center [Infinite G]
    (tors : ∀ x : G, IsOfFinOrder x → Odd (orderOf x))
    (C : Subgroup G) [IsCyclic C] [C.Normal] [C.FiniteIndex] :
    C ≤ center G ∧ ∀ x ∈ C, IsOfFinOrder x → x = 1 := by
  obtain ⟨u,sur⟩ := exists_zpow_surjective C
  have rep (x : G) (hx : x ∈ C) : ∃ k : ℤ, u.val^k = x := by
    obtain ⟨k,e⟩ := sur ⟨x,hx⟩
    exact ⟨k,congrArg Subtype.val e⟩
  have hi : ¬IsOfFinOrder u.val := by
    intro fin
    have incl : C ≤ zpowers u.val := fun x hx => mem_zpowers_iff.mpr (rep x hx)
    have := fin.finite_zpowers
    exact (inferInstance : Infinite G).not_finite ((finite_iff_finite_and_finiteIndex C).mpr
      ⟨Finite.of_injective (inclusion incl) (inclusion_injective incl),inferInstance⟩)
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr hi
  have gen : u.val ∈ center G := by
    apply mem_center_iff.mpr
    intro g
    obtain ⟨m,hm⟩ := rep _ ((inferInstance : C.Normal).conj_mem _ u.property g)
    change u.val^m = MulAut.conj g u.val at hm
    have one : m = 1 := by
      by_cases h : IsOfFinOrder g
      · have act (n : ℕ) : MulAut.conj (g^n) u.val = u.val^(m^n) := by
          induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ', map_mul,MulAut.mul_apply,ih,map_zpow,← hm,← zpow_mul,pow_succ']
        apply (tors g h).pow_injective
        apply inj
        dsimp only
        rw [← act,pow_orderOf_eq_one,one_pow,zpow_one]
        simp
      obtain ⟨k,hk⟩ := rep _ (C.pow_index_mem g)
      have nz : k ≠ 0 := by
        intro z
        apply h
        exact isOfFinOrder_iff_pow_eq_one.mpr
          ⟨_,Nat.pos_of_ne_zero C.index_ne_zero_of_finite,by rw [← hk,z,zpow_zero]⟩
      apply mul_right_cancel₀ nz
      apply inj
      dsimp only
      rw [zpow_mul,hm,← map_zpow,one_mul,hk,MulAut.conj_apply]
      group
    rw [one,zpow_one,MulAut.conj_apply] at hm
    exact (mul_inv_eq_iff_eq_mul.mp hm.symm)
  constructor
  · intro x hx
    obtain ⟨r,rfl⟩ := rep x hx
    exact (center G).zpow_mem gen _
  intro x hx ht
  obtain ⟨r,rfl⟩ := rep x hx
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_zpow_eq_one.mp ht
  rw [← zpow_mul] at e
  have a : r*n = 0 := inj (e.trans (zpow_zero _).symm)
  rw [(mul_eq_zero.mp a).resolve_right hn,zpow_zero]

theorem odd_transfer [Infinite G] [Group.IsVirtuallyCyclic G]
    (tors : ∀ x : G, IsOfFinOrder x → Odd (orderOf x)) :
    ∃ C : Subgroup G, IsCyclic C ∧ ∃ f : G →* C, Finite f.ker ∧
      ∀ x : G, IsOfFinOrder x → f x = 1 := by
  obtain ⟨C,hc,fi,hn⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal G
  obtain ⟨cen,tf⟩ := odd_center tors C
  let : CommGroup C := IsCyclic.commGroup
  let f : G →* C := MonoidHom.transfer (MonoidHom.id C)
  have inj : Function.Injective (fun x : f.ker => (x.val : G ⧸ C)) := by
    intro x y he
    let a := x.val⁻¹ * y.val
    have ha : a ∈ C := QuotientGroup.eq.mp he
    have hz : f a = 1 := f.ker.mul_mem (f.ker.inv_mem x.property) y.property
    have key (k : ℕ) (g : G) (_ : g⁻¹*a^k*g ∈ C) : g⁻¹*a^k*g = a^k := by
      rw [mem_center_iff.mp (cen (C.pow_mem ha k)) g⁻¹, mul_assoc,inv_mul_cancel,mul_one]
    have pow : a^C.index = 1 := congrArg Subtype.val
      ((MonoidHom.transfer_eq_pow (MonoidHom.id C) a key).symm.trans hz)
    exact Subtype.ext (inv_mul_eq_one.mp (tf a ha (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_,Nat.pos_of_ne_zero fi.index_ne_zero,pow⟩)))
  refine ⟨C,hc,f,Finite.of_injective _ inj,fun x hx => Subtype.ext (tf _ (f x).property ?_)⟩
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← coe_pow,← map_pow,e,map_one,coe_one]⟩

/-- The finite normal kernel consists exactly of the torsion elements.
The surjection is onto an infinite cyclic group, with no bound on
the orders in the hypothesis. -/
theorem odd_elementary [Group.IsVirtuallyCyclic G]
    (tors : ∀ x : G, IsOfFinOrder x → Odd (orderOf x)) :
    Finite G ∨ ∃ (C : Subgroup G) (A : Subgroup C) (_ : Infinite A) (_ : IsCyclic A)
      (f : G →* A), Function.Surjective f ∧ Finite f.ker ∧
        ∀ x : G, x ∈ f.ker ↔ IsOfFinOrder x := by
  cases finite_or_infinite G with
  | inl fin => exact Or.inl fin
  | inr inf =>
    obtain ⟨C,hc,f,fin,kill⟩ := odd_transfer tors
    have hi : Infinite f.range := by
      constructor
      intro h
      exact inf.not_finite ((finite_iff_finite_and_finiteIndex f.ker).mpr
        ⟨fin,inferInstance⟩)
    have eq : f.rangeRestrict.ker = f.ker := by
      ext x
      exact Subtype.ext_iff
    refine Or.inr ⟨C,f.range,hi,inferInstance,f.rangeRestrict,f.rangeRestrict_surjective,
      by rw [eq]; exact fin,?_⟩
    rw [eq]
    intro x
    constructor
    · intro hx
      obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp
        (isOfFinOrder_of_finite (⟨x,hx⟩ : f.ker))
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val e⟩
    exact kill x

end Engel
