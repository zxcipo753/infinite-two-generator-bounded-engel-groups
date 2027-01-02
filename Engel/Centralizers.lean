module

public import Engel.Coefficients

@[expose] public section

namespace Engel.NC
open Subgroup

variable (s : Size)

theorem nat_power {u v : U s} (h : u ∈ zpowers v) : ∃ n : ℕ, v^n = u :=
  (isOfFinOrder_iff_pow_eq_one.mpr ⟨s.p,s.prime.pos,power s v⟩).mem_powers_iff_mem_zpowers.mpr h

theorem reverse_generator {u v : U s} (h : u ∈ zpowers v) (hne : u ≠ 1) : v ∈ zpowers u := by
  obtain ⟨n,rfl⟩ := nat_power s h
  have hv : v ≠ 1 := by intro he; rw [he,one_pow] at hne; contradiction
  rw [mem_zpowers_pow_iff,prime_order s.prime (power s v) hv]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.symm
  apply s.prime.coprime_iff_not_dvd.mpr
  rintro ⟨k,rfl⟩
  exact hne (by rw [pow_mul,power,one_pow])

theorem gen_order (b : Bool) : orderOf (gen s b) = s.p := by
  apply prime_order s.prime (power s _)
  intro h
  have e := linear_gen s b b
  have : Fact s.p.Prime := ⟨s.prime⟩
  rw [h,identity,ite_eq_left rfl] at e
  exact zero_ne_one e

theorem remove_pure (b : Bool) (u : U s) :
    ∃ v ∈ zpowers (gen s b), same s b (v⁻¹ * u) 1 := by
  obtain ⟨n,hn⟩ := pure_match s b u
  have h (k : ℕ) : same s b (gen s b ^ k * u) (gen s b ^ k * gen s b ^ n) := by
    induction k with
    | zero => simpa using hn
    | succ k ih =>
      rw [pow_succ',mul_assoc,mul_assoc]
      exact same_step s b ih
  have hx := npow_mem_zpowers (gen s b) n
  obtain ⟨m,hm⟩ := nat_power s (inv_mem hx)
  have he := h m
  rw [hm,inv_mul_cancel] at he
  exact ⟨_,hx,he⟩

theorem pure_central (b : Bool) (u : U s) (h : same s b u 1)
    (hu : Commute u (gen s b)) : u ∈ level s s.c := by
  change Deep s.c (ev s u - 1)
  intro w hw
  rw [coeff_sub,Pi.sub_apply,sub_eq_zero,← map_one (ev s)]
  change coef s u w = coef s 1 w
  rcases decompose b w with e|⟨k,v,rfl⟩
  · exact e.symm ▸ h w.length hw.le
  rw [mixed s b u hu k v (by simp at hw; omega)]
  exact (mixed s b 1 (Commute.one_left _) k v (by simp at hw; omega)).symm

/-- The full product description, including the converse and all
nonidentity powers of either generator. -/
theorem centralizer (b : Bool) {a : U s} (ha : a ∈ zpowers (gen s b)) (hne : a ≠ 1)
    (u : U s) : Commute u a ↔
      ∃ v ∈ zpowers (gen s b), ∃ z ∈ level s s.c, u = v*z := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := nat_power s (reverse_generator s ha hne)
    have hg : Commute u (gen s b) := hm ▸ h.pow_right m
    obtain ⟨v,hv,he⟩ := remove_pure s b u
    obtain ⟨n,rfl⟩ := nat_power s hv
    have comm := ((Commute.refl (gen s b)).pow_left n).inv_left
    exact ⟨_,hv,_,pure_central s b _ he (comm.mul_left hg),(mul_inv_cancel_left _ _).symm⟩
  rintro ⟨v,hv,z,hz,rfl⟩
  obtain ⟨n,rfl⟩ := nat_power s hv
  obtain ⟨m,rfl⟩ := nat_power s ha
  exact (((Commute.refl _).pow_left n).pow_right m).mul_left (central s z hz _)

/-- On a conjugate of either cyclic group the corresponding degree-one
coefficient determines the element. -/
theorem linear_injective (b : Bool) (g : U s) :
    Set.InjOn (fun x => coef s x [b]) (zpowers (g * gen s b * g⁻¹) : Set (U s)) := by
  intro x hx y hy e
  obtain ⟨n,rfl⟩ := nat_power s hx
  obtain ⟨m,rfl⟩ := nat_power s hy
  change coef s (_ ^ n) [b] = coef s (_ ^ m) [b] at e
  rw [linear_pow,linear_pow,linear_conj,linear_gen,ite_eq_left rfl,mul_one,mul_one] at e
  have hm := ZMod.natCast_eq_natCast_iff _ _ s.p |>.mp e
  let a := g * gen s b * g⁻¹
  calc
    a^n = a^(n % s.p) := by
      conv_lhs => rw [← Nat.mod_add_div n s.p,pow_add,pow_mul,power,one_pow,mul_one]
    _ = a^(m % s.p) := by rw [show n % s.p = m % s.p from hm]
    _ = a^m := by
      conv_rhs => rw [← Nat.mod_add_div m s.p,pow_add,pow_mul,power,one_pow,mul_one]

theorem normalizer_trivial (b : Bool) (g u : U s)
    (hu : u ∈ normalizer (zpowers (g * gen s b * g⁻¹) : Set (U s))) :
    ∀ x ∈ zpowers (g * gen s b * g⁻¹), Commute u x := by
  intro x hx
  have h := linear_injective s b g ((mem_normalizer_iff.mp hu x).mp hx) hx (linear_conj s b x u)
  exact mul_inv_eq_iff_eq_mul.mp h

end Engel.NC
