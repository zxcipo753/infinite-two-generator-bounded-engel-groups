module

public import Engel.Axial
public import Engel.PoleMap

@[expose] public section

namespace Engel.Stage
open Subgroup NC Factors SemidirectProduct
variable {G : Type} [Group G] {K : Subgroup G} {a : G} {σ : Size}

theorem forward_action {g : G} (ng : g ∈ normalizer (K : Set G)) (same : ∀ t ∈ K, right t g = right t a)
    (t : G) (ht : t ∈ K) : g*t*g⁻¹ = a*t*a⁻¹ := by
  have eg := same _ ((mem_normalizer_iff.mp ng t).mp ht)
  unfold right at eg
  have e := congrArg (fun z => a*z*a⁻¹) eg
  group at e
  simpa using e.symm

theorem action_of_normalizer (na : a ∈ normalizer (K : Set G)) (ord : orderOf a = σ.p) :
    ∃ α : Cp σ →* MulAut K, ∀ t : K, (α (.ofAdd 1) t).val = a*t.val*a⁻¹ := by
  let u : normalizer (K : Set G) := ⟨a,na⟩
  have pow : u^σ.p = 1 := Subtype.ext (by
    rw [Subgroup.coe_pow,← ord]; exact pow_orderOf_eq_one a)
  let f := powers σ u pow
  have e : f (.ofAdd 1) = u := by change u^(1:ZMod σ.p).val = u; rw [ZMod.val_one,pow_one]
  refine ⟨K.normalizerMonoidHom.comp f,fun t => ?_⟩
  rw [MonoidHom.comp_apply,e]
  rfl

theorem action_ext {α : Cp σ →* MulAut K} (f : Cp σ →* G)
    (gen : ∀ t : K, (α (.ofAdd 1) t).val = f (.ofAdd 1)*t.val*(f (.ofAdd 1))⁻¹)
    (z : Cp σ) (t : K) : (α z t).val = f z*t.val*(f z)⁻¹ := by
  have aux (n : ℕ) : ∀ v : K, (α ((.ofAdd 1 : Cp σ)^n) v).val =
      f ((.ofAdd 1 : Cp σ)^n)*v.val*(f ((.ofAdd 1 : Cp σ)^n))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro v
      rw [pow_succ',map_mul,map_mul,MulAut.mul_apply,gen,ih]
      group
  have e : (.ofAdd 1 : Cp σ)^z.toAdd.val = z := by
    apply Multiplicative.toAdd.injective; simp [nsmul_eq_mul]
  simpa only [e] using aux z.toAdd.val t

theorem compatible_pair (f : PairFree σ →* G) (α : Cp σ →* MulAut K)
    (act : ∀ b : Bool, ∀ t : K, (α (.ofAdd 1) t).val =
      f (inc b (.ofAdd 1)) * t.val * (f (inc b (.ofAdd 1)))⁻¹)
    (w : PairFree σ) (t : K) :
    (α (degree σ (fill σ w)) t).val = f w*t.val*(f w)⁻¹ := by
  induction w using Monoid.CoprodI.induction_on generalizing t with
  | one => simp
  | of i z =>
    change (α (degree σ (fill σ (inc i z))) t).val = f (inc i z)*t.val*(f (inc i z))⁻¹
    rw [fill_inc,degree_port]
    exact action_ext (f.comp (inc i)) (act i) z t
  | mul x y hx hy =>
    rw [map_mul,map_mul,map_mul,map_mul,MulAut.mul_apply,hx,hy]; group

theorem semidirect_map (f : PairFree σ →* G) (α : Cp σ →* MulAut K)
    (act : ∀ b : Bool, ∀ t : K, (α (.ofAdd 1) t).val =
      f (inc b (.ofAdd 1)) * t.val * (f (inc b (.ofAdd 1)))⁻¹)
    (disj : ∀ w, f w ∈ K → w = 1) :
    ∃ i : PairE σ α →* G, Function.Injective i ∧ ∀ v, i v = v.left.val * f v.right := by
  let i : PairE σ α →* G := SemidirectProduct.lift K.subtype f
    (fun w => MonoidHom.ext (compatible_pair f α act w))
  refine ⟨i,?_,fun _ => rfl⟩
  have ker (v) (h : i v = 1) : v = 1 := by
    change v.left.val * f v.right = 1 at h
    have e : v.right = 1 := disj _ (by rw [eq_inv_of_mul_eq_one_right h]; exact K.inv_mem v.left.property)
    rw [e,map_one,mul_one] at h
    exact SemidirectProduct.ext (Subtype.ext h) e
  intro x y h
  exact mul_inv_eq_one.mp (ker _ (by rw [map_mul,map_inv,h,mul_inv_cancel]))

end Engel.Stage
