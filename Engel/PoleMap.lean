module

public import Engel.PairBridge
public import Engel.Pair

@[expose] public section

namespace Engel.Stage
open Subgroup Factors NC

variable {Y : Stage} {D ρ ℓ : ℝ} {x y q s : Y.X} {T : Set Y.X}

theorem Panel.reverse (h : Panel D ρ ℓ x y q s T) :
    Panel D ρ ℓ q s x y T := by
  refine ⟨h.hyp,h.delta,h.scale,h.large,h.last,h.first,h.stop,h.start,?_⟩
  intro u v hu hv z hz
  have t := h.read v u hv hu z hz
  exact ⟨(gp_comm _ _ _).trans_le t.1,t.2.2,t.2.1⟩

variable {G : Type} [Group G] {σ : Size} {a : G}

def powerPort (ord : orderOf a = σ.p) : Cp σ →* G where
  toFun u := a ^ u.toAdd.val
  map_one' := by change a ^ (0 : ZMod σ.p).val = 1; simp
  map_mul' x y := by
    change a ^ (x.toAdd+y.toAdd).val = _
    rw [ZMod.val_add,← pow_add]
    simpa only [ord] using pow_mod_orderOf a (x.toAdd.val+y.toAdd.val)

theorem powerPort_ne (ord : orderOf a = σ.p) {z : Cp σ} (hne : z ≠ 1) :
    powerPort ord z ≠ 1 := by
  intro e
  have h := orderOf_dvd_of_pow_eq_one (show a^z.toAdd.val = 1 from e)
  rw [ord] at h
  apply hne
  apply Multiplicative.toAdd.injective
  have k := (ZMod.natCast_eq_zero_iff z.toAdd.val σ.p).mpr h
  rw [ZMod.natCast_zmod_val] at k
  exact k

def pole (g : G) (i : Bool) : G := if i then g else 1

def poleMap (ord : orderOf a = σ.p) (g : G) : PairFree σ →* G :=
  Monoid.CoprodI.lift (M := fun _ : Bool => Cp σ)
    (fun i => (MulAut.conj (pole g i)).toMonoidHom.comp (powerPort ord))

theorem poleMap_inc (ord : orderOf a = σ.p) (g : G) (i : Bool) (z : Cp σ) :
    poleMap ord g (inc i z) = pole g i * powerPort ord z * (pole g i)⁻¹ :=
  Monoid.CoprodI.lift_of (M := fun _ : Bool => Cp σ) (i := i)
    (fun j => (MulAut.conj (pole g j)).toMonoidHom.comp (powerPort ord)) z

theorem poleMap_generators (ord : orderOf a = σ.p) (g : G) :
    poleMap ord g (inc false (.ofAdd 1)) = a ∧
    poleMap ord g (inc true (.ofAdd 1)) = g*a*g⁻¹ := by
  have t : powerPort ord (.ofAdd 1) = a := by
    change a^(1 : ZMod σ.p).val = a
    rw [ZMod.val_one,pow_one]
  simp [poleMap_inc,pole,t]

theorem poleMap_sub (ord : orderOf a = σ.p) (g : G) (w : PairFree σ) :
    poleMap ord g w ∈ closure ({a,g*a*g⁻¹} : Set G) := by
  rcases split_first w with e|⟨b,z,v,_,_,e,_,lt⟩
  · rw [e,map_one]; exact one_mem _
  have h := poleMap_sub ord g v
  rw [e,map_mul,poleMap_inc]
  apply mul_mem _ h
  change (MulAut.conj (pole g b)) (a^z.toAdd.val) ∈ _
  rw [map_pow]
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  cases b <;> simp [pole,MulAut.conj_apply]
termination_by len w
decreasing_by omega

theorem poleMap_range (ord : orderOf a = σ.p) (g : G) :
    (poleMap ord g).range = closure ({a,g*a*g⁻¹} : Set G) := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact poleMap_sub ord g w
  rw [closure_le]
  obtain ⟨ha,hb⟩ := poleMap_generators ord g
  rintro _ (rfl|rfl)
  · exact ⟨_,ha⟩
  exact ⟨_,hb⟩

end Engel.Stage
