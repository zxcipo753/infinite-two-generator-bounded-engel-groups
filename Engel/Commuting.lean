module

public import Engel.Independence

@[expose] public section

namespace Engel.NC
open Subgroup

variable (s : Size)

def AxisGen (x : U s) : Prop := ∃ (i : Bool) (g : U s), x = g * gen s i * g⁻¹

def Outside (u : U s) : Prop := ∀ x, AxisGen s x → u ∉ zpowers x

theorem degree_gen (i : Bool) : degree s (gen s i) = .ofAdd 1 := by
  rw [← fill_gen,fill_inc,degree_port]

theorem degree_conj (x g : U s) : degree s (g*x*g⁻¹) = degree s x := by
  rw [map_mul,map_mul,map_inv,mul_comm (degree s g),mul_inv_cancel_right]

theorem degree_axis {x : U s} (h : AxisGen s x) : degree s x = .ofAdd 1 := by
  obtain ⟨i,g,rfl⟩ := h
  rw [degree_conj,degree_gen]

theorem degree_level {z : U s} (hz : z ∈ level s s.c) : degree s z = 1 := by
  have zero (i : Bool) : coef s z [i] = 0 := by
    have e := (show Deep s.c (ev s z - 1) from hz) [i] (by simp; have := s.two; omega)
    rw [coeff_sub,Pi.sub_apply,coeff_one] at e
    simpa [mono,coef] using e
  change Multiplicative.ofAdd (coef s z [false] + coef s z [true]) = 1
  rw [zero,zero,zero_add]; rfl

theorem axis_degree_inj {x : U s} (hx : AxisGen s x) : Set.InjOn (degree s) (zpowers x) := by
  intro a ha b hb h
  obtain ⟨m,rfl⟩ := nat_power s ha
  obtain ⟨n,rfl⟩ := nat_power s hb
  obtain ⟨i,g,rfl⟩ := hx
  apply linear_injective s i g ha hb
  rw [map_pow,map_pow,degree_conj,degree_gen] at h
  have e := congrArg Multiplicative.toAdd h
  simp only [toAdd_pow,nsmul_eq_mul] at e
  change (m : ZMod s.p) * 1 = n * 1 at e
  rw [mul_one,mul_one] at e
  dsimp only
  rw [linear_pow,linear_pow,e]

theorem axis_level {x u : U s} (hx : AxisGen s x) (hu : u ∈ zpowers x)
    (hz : u ∈ level s s.c) : u = 1 :=
  axis_degree_inj s hx hu (one_mem _) ((degree_level s hz).trans (map_one _).symm)

/-- Commuting conjugate coordinates differ only in the last layer. -/
theorem neighbors {x y : U s} (hx : AxisGen s x) (hy : AxisGen s y) (h : Commute x y) :
    ∃ z ∈ level s s.c, ∃ g : U s, y = x*z ∧ g*x*g⁻¹ = y := by
  obtain ⟨i,g,rfl⟩ := hx
  obtain ⟨j,t,rfl⟩ := hy
  let u := g⁻¹*(t*gen s j*t⁻¹)*g
  have hh : Commute u (gen s i) := by
    have e := h.symm.map (MulAut.conj g⁻¹)
    simp only [MulAut.conj_apply,inv_inv] at e
    rwa [show g⁻¹*(g*gen s i*g⁻¹)*g = gen s i by group] at e
  have hn : gen s i ≠ 1 := by
    intro he; have ho := gen_order s i; rw [he,orderOf_one] at ho; exact s.prime.ne_one ho.symm
  obtain ⟨v,hv,z,hz,hu⟩ := (centralizer s i (mem_zpowers _) hn u).mp hh
  have e : degree s u = .ofAdd 1 := by
    unfold u
    rw [map_mul,map_mul,map_inv,degree_conj,degree_gen,mul_comm ((degree s g)⁻¹)]
    simp [mul_assoc]
  rw [hu,map_mul,degree_level s hz,mul_one] at e
  have ax : AxisGen s (gen s i) := ⟨i,1,by simp⟩
  obtain rfl : v = gen s i := axis_degree_inj s ax hv (mem_zpowers _) (e.trans (degree_gen s i).symm)
  have hj : i = j := by
    have hc := congrArg (fun a => coef s a [i]) hu
    have ez : coef s z [i] = 0 := by
      have he := (show Deep s.c (ev s z - 1) from hz) [i] (by simp; have := s.two; omega)
      simpa [coeff_sub,coeff_one,mono,coef] using he
    change coef s u [i] = coef s (gen s i*z) [i] at hc
    unfold u at hc
    rw [show g⁻¹*(t*gen s j*t⁻¹)*g = (g⁻¹*t)*gen s j*(g⁻¹*t)⁻¹ by group,
      linear_conj,linear,ez,add_zero,linear_gen,linear_gen,ite_eq_left rfl] at hc
    by_contra he
    rw [ite_eq_right he] at hc
    exact zero_ne_one hc
  subst j
  refine ⟨z,hz,t*g⁻¹,?_,by group⟩
  calc
    _ = g * u * g⁻¹ := by unfold u; group
    _ = _ := by rw [hu,← mul_assoc,mul_assoc (g*gen s i),(central s z hz g⁻¹).eq,← mul_assoc]

theorem shear (x z g : U s) (hz : z ∈ level s s.c) (e : g*x*g⁻¹ = x*z) (n : ℕ) :
    g^n*x*(g^n)⁻¹ = x*z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' g,show g*g^n*x*(g*g^n)⁻¹ = g*(g^n*x*(g^n)⁻¹)*g⁻¹ by group,ih,
      ← mul_assoc,mul_assoc (g*x),((central s z hz g⁻¹).pow_left n).eq,← mul_assoc,e,
      mul_assoc,pow_succ']

theorem commuting_new {x y : U s} (hx : AxisGen s x) (hy : AxisGen s y) (h : Commute x y)
    {u : U s} (hu : u ∈ zpowers x ⊔ zpowers y) (hn : Outside s u) :
    u ∈ level s s.c := by
  obtain ⟨z,hz,g,rfl,e⟩ := neighbors s hx hy h
  have : (zpowers z).Normal := by
    constructor
    intro a ha b
    obtain ⟨k,rfl⟩ := nat_power s ha
    rwa [((central s z hz b).pow_left k).symm.mul_inv_cancel]
  have sub : zpowers x ⊔ zpowers (x*z) ≤ zpowers x ⊔ zpowers z :=
    sup_le le_sup_left (zpowers_le.mpr (mul_mem (mem_sup_left (mem_zpowers _))
      (mem_sup_right (mem_zpowers _))))
  obtain ⟨a,ha,d,hd,rfl⟩ := mem_sup_of_normal_right.mp (sub hu)
  by_cases he : a = 1
  · rw [he,one_mul]; exact (zpowers_le.mpr hz) hd
  obtain ⟨n,rfl⟩ := nat_power s ha
  obtain ⟨m,rfl⟩ := nat_power s hd
  by_cases zz : z = 1
  · exfalso; apply hn x hx; simp [zz]
  have nz : z^n ≠ 1 := by
    intro h'
    have hd' := orderOf_dvd_of_pow_eq_one h'
    rw [prime_order s.prime (power s z) zz] at hd'
    obtain ⟨k,hk⟩ := hd'
    rw [hk,pow_mul,power,one_pow] at he
    contradiction
  obtain ⟨k,hk⟩ := nat_power s (reverse_generator s (npow_mem_zpowers z n) nz)
  have eq : (g^(k*m)*x*(g^(k*m))⁻¹)^n = x^n*z^m := by
    rw [shear s x z g hz e,((central s z hz x).pow_left (k*m)).symm.mul_pow,
      ← pow_mul, mul_comm (k*m),pow_mul,pow_mul,hk]
  apply False.elim
  refine hn _ ?_ (eq ▸ npow_mem_zpowers (g^(k*m)*x*(g^(k*m))⁻¹) n)
  obtain ⟨i,t,rfl⟩ := hx
  exact ⟨i,g^(k*m)*t,by group⟩

end Engel.NC
