module

public import Engel.Retraction

@[expose] public section

namespace Engel.NC
open Subgroup SemidirectProduct

variable (s : Size) {G : Type} [Group G]

theorem cyclic_variety : V s.c s.p (Cp s) :=
  variety_embed (port s false) (port s false) (fun x y e _ => by
    simpa only [degree_port] using congrArg (degree s) e) (variety s) (variety s)

def powers (u : G) (h : u^s.p = 1) : Cp s →* G where
  toFun z := u ^ z.toAdd.val
  map_one' := by change u^(0 : ZMod s.p).val = _; simp
  map_mul' z w := by
    change u^(z.toAdd+w.toAdd).val = _
    rw [ZMod.val_add,← pow_add]
    generalize z.toAdd.val + w.toAdd.val = n
    conv_rhs => rw [← Nat.mod_add_div n s.p, pow_add,pow_mul,h,one_pow,mul_one]

theorem axial_variety (hist : History s.c s.p G) (K : Subgroup G) [Finite K]
    (g : G) (hg : g ∈ normalizer (K : Set G)) (α : Cp s →* MulAut K)
    (act : ∀ x : K, (α (.ofAdd 1) x).val = g*x.val*g⁻¹) :
    V s.c s.p (AxialQ s α) := by
  obtain ⟨P,v,le,realize⟩ := normalizer_actions hist K
  obtain ⟨z,hz,hc⟩ := realize g hg
  let u : P := ⟨z,hz⟩
  let q := powers s u (v.2.2 u)
  let j := inclusion le
  have one : q (.ofAdd 1) = u := by change u^(1 : ZMod s.p).val = u; rw [ZMod.val_one,pow_one]
  have aux (n : ℕ) (x : K) :
      j (α ((Multiplicative.ofAdd 1)^n) x) =
      q ((Multiplicative.ofAdd 1)^n) * j x * (q ((Multiplicative.ofAdd 1)^n))⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he (y : K) : j (α (.ofAdd 1) y) = u * j y * u⁻¹ :=
        Subtype.ext ((act y).trans (hc y y.property).symm)
      rw [pow_succ',map_mul,map_mul,one,MulAut.mul_apply,he,ih]
      group
  have compat (w : Cp s) :
      j.comp (α w).toMonoidHom = (MulAut.conj (q w)).toMonoidHom.comp j := by
    apply MonoidHom.ext
    intro x
    have eq : (Multiplicative.ofAdd 1 : Cp s)^w.toAdd.val = w := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    have a := aux w.toAdd.val x
    rw [eq] at a
    exact a
  let r : AxialQ s α →* P := SemidirectProduct.lift j q compat
  apply variety_embed r rightHom _ v (cyclic_variety s)
  intro x y h e
  change x.right = y.right at e
  change j x.left * q x.right = j y.left * q y.right at h
  rw [e] at h
  exact SemidirectProduct.ext (inclusion_injective le (mul_right_cancel h)) e

theorem axial_class {K : Type} [Group K] (α : Cp s →* MulAut K)
    (v : V s.c s.p (AxialQ s α)) :
    (⊤ : Subgroup (AxialE s α)).lowerCentralSeries s.c = ⊥ := by
  have h : (⊤ : Subgroup Cyclic).lowerCentralSeries s.c = ⊥ := by
    apply eq_bot_iff.mpr
    exact (lowerCentralSeries_antitone (⊤ : Subgroup Cyclic) (show 1 ≤ s.c from
      le_trans (by decide) s.two)).trans (lowerCentralSeries_one_eq_bot_iff.mpr inferInstance).le
  apply eq_bot_iff.mpr
  intro x hx
  have left := class_map (axialMap s α) v.2.1 hx
  have right := class_map (rightHom : AxialE s α →* Cyclic) h hx
  exact mem_bot.mpr (SemidirectProduct.ext
    (congrArg (fun y : AxialQ s α => y.left) left) right)

end Engel.NC
