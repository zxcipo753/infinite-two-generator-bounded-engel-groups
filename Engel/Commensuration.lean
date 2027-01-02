module

public import Engel.Elementary

@[expose] public section

/-! The algebraic commensurator of an infinite cyclic subgroup. The two
exponents can have different signs. No assertion about ideal ends is used. -/
namespace Engel
open Subgroup
variable {G : Type} [Group G]

def powerGroup (g : G) : Subgroup G where
  carrier := {h | ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ MulAut.conj h (g^i) = g^j}
  one_mem' := ⟨1,1,one_ne_zero,one_ne_zero,by simp⟩
  inv_mem' := by
    rintro h ⟨i,j,hi,hj,he⟩
    refine ⟨j,i,hj,hi,?_⟩
    rw [← he,MulAut.conj_apply,MulAut.conj_apply]
    group
  mul_mem' := by
    rintro a b ⟨i,j,hi,hj,h⟩ ⟨k,l,hk,hl,t⟩
    refine ⟨k*i,j*l,mul_ne_zero hk hi,mul_ne_zero hj hl,?_⟩
    rw [map_mul, MulAut.mul_apply,zpow_mul,map_zpow,t,← zpow_mul,mul_comm l i,
      zpow_mul,map_zpow,h,zpow_mul]

theorem powerGroup_self (g : G) : g ∈ powerGroup g :=
  ⟨1,1,one_ne_zero,one_ne_zero,by rw [zpow_one,MulAut.conj_apply]; group⟩

theorem powerGroup_pow {g h : G} (hh : h ∈ powerGroup g) (k : ℕ) :
    h ∈ powerGroup (g^k) := by
  obtain ⟨i,j,hi,hj,e⟩ := hh
  refine ⟨i,j,hi,hj,?_⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, map_zpow,e,← zpow_mul,
    mul_comm,zpow_mul]

theorem common_powers {F : Subgroup G} (vc : Group.IsVirtuallyCyclic F)
    {a b : G} (ha : a ∈ F) (hb : b ∈ F)
    (ia : ¬IsOfFinOrder a) (ib : ¬IsOfFinOrder b) :
    ∃ i j : ℤ, i ≠ 0 ∧ j ≠ 0 ∧ a^i = b^j := by
  obtain ⟨C,_,fi,_⟩ := Group.IsVirtuallyCyclic.exists_isCyclic_and_finiteIndex_and_normal F
  obtain ⟨u,sur⟩ := exists_zpow_surjective C
  have pos : C.index ≠ 0 := fi.index_ne_zero
  have aux (x : G) (hx : x ∈ F) (inf : ¬ IsOfFinOrder x) :
      ∃ r : ℤ, r ≠ 0 ∧ u.val.val^r = x^(C.index : ℤ) := by
    let v : F := ⟨x,hx⟩
    obtain ⟨r,e⟩ := sur ⟨_,C.pow_index_mem v⟩
    have t := congrArg (fun z : C => z.val.val) e
    simp only [coe_zpow,coe_pow] at t
    have he : u.val.val^r = x^C.index := t
    refine ⟨r,fun h => inf (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨_,Nat.pos_of_ne_zero pos,?_⟩),by rwa [zpow_natCast]⟩
    rw [← he,h,zpow_zero]
  obtain ⟨i,hi,e⟩ := aux a ha ia
  obtain ⟨j,hj,f⟩ := aux b hb ib
  have hp : (C.index:ℤ) ≠ 0 := by exact_mod_cast pos
  exact ⟨_,_,mul_ne_zero hp hj,mul_ne_zero hp hi,by
    rw [zpow_mul,zpow_mul,← e,← f,← zpow_mul,← zpow_mul,mul_comm]⟩

theorem powerGroup_maximal {F : Subgroup G} (vc : Group.IsVirtuallyCyclic F)
    {g : G} (inf : ¬ IsOfFinOrder g) (hg : g ∈ F) : F ≤ powerGroup g := by
  intro h hh
  have hi : ¬IsOfFinOrder (MulAut.conj h g) := by
    intro fin
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    apply inf
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,(MulAut.conj h).injective
      (by rw [map_pow,he,map_one])⟩
  obtain ⟨i,j,pi,pj,e⟩ := common_powers vc
    (show MulAut.conj h g ∈ F from F.mul_mem (F.mul_mem hh hg) (F.inv_mem hh)) hg hi inf
  exact ⟨i,j,pi,pj,by rw [map_zpow,e]⟩

theorem powerGroup_rigidity {g : G} (inf : ¬IsOfFinOrder g)
    (vc : Group.IsVirtuallyCyclic (powerGroup g)) (h : G)
    (hh : h⁻¹*g*h ∈ powerGroup g) : h ∈ powerGroup g := by
  have hi : ¬ IsOfFinOrder (h⁻¹*g*h) := by
    intro fin
    obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    apply inf
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by
      rw [show g = MulAut.conj h (h⁻¹*g*h) by rw [MulAut.conj_apply]; group,
        ← map_pow,he,map_one]⟩
  obtain ⟨i,j,pi,pj,e⟩ := common_powers vc hh (powerGroup_self g) hi inf
  exact ⟨j,i,pj,pi,by rw [← e,map_zpow,
    show MulAut.conj h (h⁻¹*g*h) = g by rw [MulAut.conj_apply]; group]⟩

end Engel
