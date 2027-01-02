module

public import Engel.VirtuallyCyclic

@[expose] public section

namespace Engel
open Subgroup
variable {G H C : Type} [Group G] [Group H] [Group C] {c p : ℕ}

theorem transfer_coordinates [Infinite H] [IsCyclic C] (f : H →* C) [Finite f.ker] :
    ∃ (t : H) (r : H → ℤ), (∀ x, f t ^ r x = f x) ∧
      (∀ x y, r (x*y) = r x + r y) ∧ ∀ x, f x = 1 → r x = 0 := by
  obtain ⟨u,sur⟩ := exists_zpow_surjective f.range
  obtain ⟨t,ht⟩ := f.rangeRestrict_surjective u
  have rep (x : H) : ∃ i : ℤ, f t ^ i = f x := by
    obtain ⟨i,e⟩ := sur (f.rangeRestrict x)
    rw [← ht] at e
    exact ⟨i,congrArg Subtype.val e⟩
  have inf : ¬IsOfFinOrder (f t) := by
    intro hf
    have sub : f.range ≤ zpowers (f t) := by
      rintro _ ⟨x,rfl⟩
      exact mem_zpowers_iff.mpr (rep x)
    have := hf.finite_zpowers
    have : Finite f.range := Finite.of_injective _ (inclusion_injective sub)
    exact (inferInstance : Infinite H).not_finite
      ((finite_iff_finite_and_finiteIndex f.ker).mpr ⟨inferInstance,inferInstance⟩)
  have inj := injective_zpow_iff_not_isOfFinOrder.mpr inf
  choose r hr using rep
  exact ⟨t,r,hr,fun x y => inj (by dsimp only; rw [hr,zpow_add,hr,hr,map_mul]),
    fun x e => inj (by dsimp only; rw [hr,e,zpow_zero])⟩

theorem same_action_powers (K : Subgroup G) (a b : G)
    (na : a ∈ normalizer (K : Set G))
    (h : ∀ z ∈ K, a*z*a⁻¹ = b*z*b⁻¹) (i : ℤ) (x : G) (hx : x ∈ K) :
    a^i*x*(a^i)⁻¹ = b^i*x*(b^i)⁻¹ := by
  have aux (u v : G) (nu : u ∈ normalizer (K : Set G))
      (e : ∀ z ∈ K, u*z*u⁻¹ = v*z*v⁻¹) (n : ℕ) :
      u^n*x*(u^n)⁻¹ = v^n*x*(v^n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have m := (mem_normalizer_iff.mp ((normalizer (K : Set G)).pow_mem nu n) x).mp hx
      rw [pow_succ' u,pow_succ' v]
      calc
        _ = u*(u^n*x*(u^n)⁻¹)*u⁻¹ := by group
        _ = v*(v^n*x*(v^n)⁻¹)*v⁻¹ := by rw [e _ m,ih]
        _ = _ := by group
  cases i with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,zpow_natCast]
    exact aux a b na h n
  | negSucc n =>
    rw [zpow_negSucc,zpow_negSucc,← inv_pow a,← inv_pow b]
    apply aux _ _ ((normalizer (K : Set G)).inv_mem na)
    intro z hz
    have e := h _ ((mem_normalizer_iff''.mp na z).mp hz)
    rw [inv_inv,inv_inv]
    calc
      _ = b⁻¹*(b*(a⁻¹*z*a)*b⁻¹)*b := by group
      _ = _ := by rw [← e]; group

/-- Replace the lift of an infinite cyclic generator by a finite
normalizer representative. The resulting homomorphism is faithful on
the finite kernel of f. -/
theorem finite_model [Infinite H] [IsCyclic C] (f : H →* C) [Finite f.ker]
    (hist : History c p G) (j : H →* G) :
    ∃ (P : Subgroup G) (φ : H →* P), V c p P ∧ ∀ x, f x = 1 → (φ x).val = j x := by
  obtain ⟨t,r,hr,add,z⟩ := transfer_coordinates f
  let K := f.ker.map j
  have : Finite K := ((Set.finite_coe_iff.mp (inferInstance : Finite f.ker)).image j).to_subtype
  have norm : j t ∈ normalizer (K : Set G) := by
    apply normalizes_finite
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨t*y*t⁻¹,(inferInstance : f.ker.Normal).conj_mem _ hy t,
      by rw [map_mul,map_mul,map_inv]⟩
  obtain ⟨P,hP,le,realize⟩ := normalizer_actions hist K
  obtain ⟨u,hu,eq⟩ := realize _ norm
  let a := j t
  let k := fun x => j x * (a^r x)⁻¹
  have km (x : H) : k x ∈ K := by
    refine ⟨x * (t^r x)⁻¹,MonoidHom.mem_ker.mpr ?_,?_⟩
    · rw [map_mul,map_inv,map_zpow,hr,mul_inv_cancel]
    · rw [map_mul,map_inv,map_zpow]
  let φ : H → P := fun x => ⟨k x * u^r x,P.mul_mem (le (km x)) (P.zpow_mem hu _)⟩
  have mul (x y : H) : φ (x*y) = φ x * φ y := by
    apply Subtype.ext
    change k (x*y)*u^r (x*y) = k x * u^r x * (k y * u^r y)
    have e := same_action_powers K a u norm (fun w hw => (eq w hw).symm) (r x) (k y) (km y)
    rw [add,zpow_add]
    calc
      _ = k x * (a^r x * k y * (a^r x)⁻¹) * (u^r x * u^r y) := by
        unfold k
        rw [map_mul,add,zpow_add]
        group
      _ = _ := by rw [e]; group
  refine ⟨P,MonoidHom.mk' φ mul,hP,fun x hx => ?_⟩
  change k x * u^r x = _
  unfold k
  rw [z _ hx,zpow_zero,zpow_zero,inv_one,mul_one,mul_one]

theorem elementary_class (hist : History c p G) (odd : Odd p) (pos : 0 < c)
    (F : Subgroup G) (vc : Group.IsVirtuallyCyclic F) :
    (⊤ : Subgroup F).lowerCentralSeries c = ⊥ := by
  cases finite_or_infinite F with
  | inl fin => exact (history_variety hist F fin).2.1
  | inr inf =>
    have ht (x : F) (hx : IsOfFinOrder x) : x^p = 1 := by
      obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
      exact Subtype.ext (torsion_power hist x.val (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨n,hn,congrArg Subtype.val e⟩))
    obtain ⟨C,hc,f,fin,_⟩ := cyclic_transfer odd ht
    obtain ⟨P,φ,hP,agree⟩ := finite_model f hist F.subtype
    have comm : (⊤ : Subgroup C).lowerCentralSeries c = ⊥ := by
      let : CommGroup C := IsCyclic.commGroup
      exact eq_bot_iff.mpr ((lowerCentralSeries_antitone (⊤ : Subgroup C)
        (show 1 ≤ c from pos)).trans (lowerCentralSeries_one_eq_bot_iff.mpr inferInstance).le)
    apply eq_bot_iff.mpr
    intro x hx
    have e := agree x (class_map f comm hx)
    rw [class_map φ hP.2.1 hx,coe_one] at e
    exact mem_bot.mpr (Subtype.ext e.symm)

end Engel
