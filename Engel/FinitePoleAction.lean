module

public import Engel.KernelCosets

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G] {K H : Subgroup G} {g a b : G}

theorem finite_conjugates [Finite H] (all : ∀ n : ℕ, MulAut.conj (g^n) a ∈ H) :
    a ∈ powerGroup g := by
  let f : ℕ → H := fun n => ⟨_,all n⟩
  have bad : ¬ Function.Injective f := fun inj => (inferInstance : Infinite ℕ).not_finite
    (Finite.of_injective _ inj)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,e,ne⟩ := bad
  have he : g^i*a*(g^i)⁻¹ = g^j*a*(g^j)⁻¹ := congrArg Subtype.val e
  have nz : (i:ℤ)-j ≠ 0 := by omega
  refine ⟨_,_,nz,nz,?_⟩
  have commute : g^((i:ℤ)-j) * a = a * g^((i:ℤ)-j) := by
    rw [zpow_sub,zpow_natCast,zpow_natCast]
    have eq : g^i * (g^j)⁻¹ = (g^j)⁻¹ * g^i := ((Commute.refl g).pow_pow i j).inv_right.eq
    rw [eq]
    calc
      _ = (g^j)⁻¹ * (g^i*a*(g^i)⁻¹) * g^i := by group
      _ = _ := by rw [he]; group
  rw [MulAut.conj_apply,← commute,mul_inv_cancel_right]

theorem ModK.power_group [Finite K] {i : ℕ}
    (ng : g ∈ normalizer (K : Set G)) (na : a ∈ normalizer (K : Set G))
    (fa : IsOfFinOrder a) (h : ModK K (MulAut.conj g a) (a^i)) : a ∈ powerGroup g := by
  have := fa.finite_zpowers
  have := finite_join (zpowers_le.mpr na)
  apply finite_conjugates (H := K ⊔ zpowers a)
  intro n
  exact (h.iterate ng na n).mem le_sup_left
    ((show zpowers a ≤ K ⊔ zpowers a from le_sup_right)
      ((zpowers a).pow_mem (mem_zpowers _) _))

theorem normalizes_radical [Finite K] (norm : H ≤ normalizer (K : Set G))
    (largest : ∀ N : Subgroup G, Finite N → H ≤ normalizer (N : Set G) → N ≤ K)
    (ng : g ∈ normalizer ((K ⊔ H : Subgroup G) : Set G)) :
    g ∈ normalizer (K : Set G) := by
  let N := K.map (MulAut.conj g).toMonoidHom
  have fin : Finite N := ((Set.finite_coe_iff.mp (inferInstance : Finite K)).image _).to_subtype
  have sub : H ≤ normalizer (N : Set G) := by
    intro h hh
    apply normalizes_finite
    rintro _ ⟨v,hv,rfl⟩
    have m := (mem_normalizer_iff''.mp ng _).mp ((show H ≤ K ⊔ H from le_sup_right) hh)
    have k := (mem_normalizer_iff.mp (sup_le le_normalizer norm m) v).mp hv
    refine ⟨_,k,?_⟩
    simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
    group
  exact normalizes_finite K g fun x hx => largest N fin sub (mem_map_of_mem _ hx)

namespace Stage
variable {Y : Stage} {σ : NC.Size} {K : Subgroup Y.G} {A B h : Y.G}

/-- Once a conjugator acts by powers on the two cyclic sections it
is itself in the finite kernel. Infinite order would put the two
torsion generators in the same virtually cyclic subgroup. -/
theorem power_action_kernel (geo : Geometry Y) (hist : History σ.c σ.p Y.G)
    [Finite K] (largest : ∀ N : Subgroup Y.G, Finite N →
      closure ({A,B} : Set Y.G) ≤ normalizer (N : Set Y.G) → N ≤ K)
    (na : A ∈ normalizer (K : Set Y.G)) (nb : B ∈ normalizer (K : Set Y.G))
    (nh : h ∈ normalizer (K : Set Y.G)) (fa : IsOfFinOrder A) (fb : IsOfFinOrder B)
    (inf : ¬ IsOfFinOrder (A*B)) {i j : ℕ}
    (ea : ModK K (MulAut.conj h A) (A^i)) (eb : ModK K (MulAut.conj h B) (B^j)) :
    h ∈ K := by
  have := geo.proper
  have := geo.discrete
  have fh : IsOfFinOrder h := by
    by_contra hinf
    obtain ⟨N,fin,all⟩ := vc_torsion hist (NC.odd σ) (powerGroup h)
      (powerGroup_cyclic geo.cover geo.segments geo.hyperbolic (by norm_num) hinf)
    exact inf (NC.finite_order N _ (N.mul_mem (all _ (ea.power_group nh na fa) fa)
      (all _ (eb.power_group nh nb fb) fb)))
  have pa := ea.fixed σ.prime nh na (torsion_power hist _ fh) (torsion_power hist _ fa)
  have pb := eb.fixed σ.prime nh nb (torsion_power hist _ fh) (torsion_power hist _ fb)
  have := fh.finite_zpowers
  exact largest _ (finite_join (zpowers_le.mpr nh))
    (Bridge.span_le (adjoin_normalized nh fh na pa) (adjoin_normalized nh fh nb pb))
    ((show zpowers h ≤ K ⊔ zpowers h from le_sup_right) (mem_zpowers h))

end Stage
end Engel
