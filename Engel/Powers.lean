module

public import Engel.MarkedLimit

@[expose] public section

namespace Engel
open Subgroup

variable {G : Type} [Group G] {p k d : ℕ}

theorem cyclic_reverse {x y : G} (hp : p.Prime) (hx : orderOf x = p)
    (hy : y ∈ zpowers x) (hn : y ≠ 1) : x ∈ zpowers y := by
  have fin := orderOf_pos_iff.mp (hx.symm ▸ hp.pos : 0 < orderOf x)
  obtain ⟨n,rfl⟩ := fin.mem_powers_iff_mem_zpowers.mpr hy
  rw [mem_zpowers_pow_iff,hx]
  exact (hp.coprime_iff_not_dvd.mpr (by rw [← hx]; exact mt orderOf_dvd_iff_pow_eq_one.mp hn)).symm.gcd_eq_one

theorem cyclic_fixed {x g : G} (hp : p.Prime) (hx : orderOf x = p)
    (hg : g*x*g⁻¹ ∈ zpowers x) (law : Law k G) : g*x*g⁻¹ = x := by
  let f := MulAut.conj g
  have step (y : G) (hy : y ∈ zpowers x) : f y ∈ zpowers x := by
    obtain ⟨n,rfl⟩ := hy
    rw [map_zpow]
    exact (zpowers x).zpow_mem hg n
  have mem (n : ℕ) : e x g⁻¹ n ∈ zpowers x := by
    induction n with
    | zero => exact mem_zpowers x
    | succ n ih =>
      rw [e,inv_inv,mul_assoc,mul_assoc]
      exact (zpowers x).mul_mem ((zpowers x).inv_mem ih) (by rw [← mul_assoc]; exact step _ ih)
  have key (n : ℕ) (h : e x g⁻¹ n = 1) : f x = x := by
    induction n with
    | zero => change x = 1 at h; rw [h,map_one]
    | succ n ih =>
      by_cases he : e x g⁻¹ n = 1
      · exact ih he
      rw [e,inv_inv,mul_assoc,mul_assoc,inv_mul_eq_one,← mul_assoc] at h
      have hh : f (e x g⁻¹ n) = e x g⁻¹ n := h.symm
      obtain ⟨m,hm⟩ := cyclic_reverse hp hx (mem n) he
      rw [← hm,map_zpow,hh]
  exact key k (law _ _)

theorem distinct_powers (hp : p.Prime) (law : Law k G) {x : G} (hx : orderOf x = p)
    {i j : ℕ} (hi : 0 < i) (hip : i < p) (hjp : j < p)
    (hc : IsConj (x^i) (x^j)) : i = j := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  have hn : x^i ≠ 1 := by
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [hx] at hd
    exact hip.not_ge (Nat.le_of_dvd hi hd)
  obtain ⟨a,ha⟩ := cyclic_reverse hp hx ((zpowers x).pow_mem (mem_zpowers _) i) hn
  have hg' : g*x*g⁻¹ ∈ zpowers x := by
    change MulAut.conj g x ∈ _
    change (x^i)^a = x at ha
    rw [← ha, map_zpow, MulAut.conj_apply, hg,ha]
    exact (zpowers x).zpow_mem ((zpowers x).pow_mem (mem_zpowers _) _) _
  have fixed : MulAut.conj g x = x := cyclic_fixed hp hx hg' law
  change MulAut.conj g (x^i) = _ at hg
  rw [map_pow,fixed] at hg
  exact pow_injOn_Iio_orderOf (x := x) (by simpa [Set.mem_Iio,hx]) (by simpa [Set.mem_Iio,hx]) hg

theorem composite_classes [Group.IsPerfect G] (hk : 0 < k) (hd : p ∣ d)
    (powG : ∀ x : G, x^p = 1) (law : Law k G)
    (π : Words →* G) (onto : Function.Surjective π) (inf : (OrderClasses G p).Infinite) :
    (OrderClasses (B k d) d).Infinite := by
  have powD (x : G) : x^d = 1 := by
    obtain ⟨r,rfl⟩ := hd
    rw [pow_mul,powG,one_pow]
  obtain ⟨q,hq⟩ := descend π powD law
  let t : Multiplicative (ZMod d) := .ofAdd 1
  let a : Words →* Multiplicative (ZMod d) := FreeGroup.lift (fun i => if i then t else 1)
  have ht : a (FreeGroup.of true) = t := by simp [a]
  have pw : ∀ x : Multiplicative (ZMod d), x^d = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  have hlaw : Law k (Multiplicative (ZMod d)) := by
    intro x y
    exact e_persist (i := 1) (by simp [e,mul_comm]) hk
  obtain ⟨r,hr⟩ := descend a pw hlaw
  have lift (x : G) : ∃ v : B k d, q v = x ∧ orderOf v = d := by
    let z := FreeGroup.of true
    have h : x * (π z)⁻¹ ∈ (commutator Words).map π := by
      rw [map_commutator_of_surjective onto, Group.IsPerfect.commutator_eq_top]
      trivial
    obtain ⟨u,hu,eq⟩ := h
    have av : a u = 1 := Abelianization.commutator_subset_ker a hu
    refine ⟨PresentedGroup.mk _ (u*z),by rw [hq,map_mul,eq,inv_mul_cancel_right],?_⟩
    apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (power_B _))
    have hh := orderOf_map_dvd r (PresentedGroup.mk _ (u*z))
    rw [hr,map_mul,av,one_mul,ht] at hh
    rw [show orderOf t = d from ZMod.addOrderOf_one d] at hh
    exact hh
  have reps (c : OrderClasses G p) : ∃ v : B k d, orderOf v = d ∧ ConjClasses.mk (q v) = c.val := by
    obtain ⟨x,_,hx⟩ := c.property
    obtain ⟨v,hv,ho⟩ := lift x
    exact ⟨v,ho,by rw [hv,hx]⟩
  choose v hv he using reps
  have : Infinite (OrderClasses G p) := Set.infinite_coe_iff.mpr inf
  have inj : Function.Injective (fun c => ConjClasses.mk (v c)) := by
    intro i j eq
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
    apply Subtype.ext
    rw [← he,← he]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨q g,by
      rw [← map_inv,← map_mul,← map_mul,hg]⟩)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact ⟨v i,hv i,rfl⟩

end Engel
