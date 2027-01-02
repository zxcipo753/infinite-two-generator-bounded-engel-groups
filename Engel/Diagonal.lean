module

public import Engel.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-! Finite generation, nilpotence and the diagonal subgroup of the reduced product.
The diagonal subgroup is presented by its kernel on the free group. -/
namespace Engel
open Subgroup Filter

variable {G H : Type*} [Group G] [Group H]

theorem push_power (f : G →* H) (hf : Function.Surjective f) {p : ℕ}
    (hp : ∀ x : G, x ^ p = 1) (x : H) : x ^ p = 1 := by
  obtain ⟨x,rfl⟩ := hf x
  rw [← map_pow, hp, map_one]

theorem push_law (f : G →* H) (hf : Function.Surjective f) {k : ℕ}
    (hk : Law k G) : Law k H := by
  intro x y
  obtain ⟨x,rfl⟩ := hf x
  obtain ⟨y,rfl⟩ := hf y
  rw [← map_e, hk, map_one]

theorem nil_finite (G : Type*) [Group G] [Group.IsNilpotent G] {p : ℕ} (hp : 0 < p) :
    Group.FG G → (∀ x : G, x ^ p = 1) → Finite G := by
  apply Group.nilpotent_center_quotient_ind (P := fun K _ _ =>
    Group.FG K → (∀ x : K, x ^ p = 1) → Finite K) G
  case hbase => intro G _ _ _ _; infer_instance
  case hstep =>
    intro G _ _ ih hfg hpow
    have hf : Finite (G ⧸ center G) :=
      ih (Group.fg_of_surjective (QuotientGroup.mk'_surjective _))
        (push_power _ (QuotientGroup.mk'_surjective _) hpow)
    have hi : (center G).FiniteIndex := finiteIndex_iff_finite_quotient.mpr hf
    apply (finite_iff_finite_and_finiteIndex (center G)).mpr
    refine ⟨Nat.finite_of_card_ne_zero ?_, hi⟩
    let _ : CommGroup (center G) :=
      { (inferInstance : Group (center G)) with
        mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x) }
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne')
      (card_dvd_exponent_pow_rank' (center G) (n := p) fun x =>
        Subtype.ext (hpow x))

/-- All generator commutators of length d+1, with the bracketing of Section 1. -/
def tests : ℕ → Set Words
  | 0 => Set.range FreeGroup.of
  | d+1 => ⋃ x ∈ tests d, Set.range (fun b : Bool => e x (FreeGroup.of b) 1)

theorem tests_finite (d : ℕ) : (tests d).Finite := by
  induction d with
  | zero => exact Set.finite_range _
  | succ d ih => exact ih.biUnion fun _ _ => Set.finite_range _

theorem tests_lower (f : Words →* G) (d : ℕ) {w : Words} (hw : w ∈ tests d) :
    f w ∈ (⊤ : Subgroup G).lowerCentralSeries d := by
  induction d generalizing w with
  | zero => exact mem_top _
  | succ d ih =>
    rw [tests] at hw
    obtain ⟨x,hx,b,rfl⟩ := Set.mem_iUnion₂.mp hw
    rw [lowerCentralSeries_succ, map_e]
    simpa only [commutatorElement_def, inv_inv, e] using
      commutator_mem_commutator (inv_mem (ih hx)) (mem_top (f (FreeGroup.of b))⁻¹)

theorem generator_test (d : ℕ) (f : Words →* G) (hf : Function.Surjective f)
    (h : ∀ w ∈ tests d, f w = 1) : Group.IsNilpotent G := by
  have gen : closure (Set.range (f ∘ FreeGroup.of)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr hf]
  induction d generalizing G with
  | zero =>
    have hb : (⊤ : Subgroup G) ≤ ⊥ := by
      rw [← gen, closure_le]
      rintro _ ⟨i,rfl⟩
      exact Subgroup.mem_bot.mpr (h _ ⟨i,rfl⟩)
    exact nilpotent_iff_lowerCentralSeries.mpr ⟨0, le_bot_iff.mp hb⟩
  | succ d ih =>
    apply Group.of_quotient_center_nilpotent
    let q := QuotientGroup.mk' (center G)
    have hq := (QuotientGroup.mk'_surjective (center G)).comp hf
    refine ih (q.comp f) hq ?_ (by
      rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top,
        MonoidHom.range_eq_top.mpr hq])
    intro x hx
    apply (QuotientGroup.eq_one_iff _).mpr
    have ht : f x ∈ centralizer (Set.range (f ∘ FreeGroup.of)) := by
      rw [mem_centralizer_iff]
      rintro _ ⟨i,rfl⟩
      have he := h _ (Set.mem_iUnion₂.mpr ⟨x,hx,i,rfl⟩ : e x (FreeGroup.of i) 1 ∈ tests (d+1))
      rw [map_e, e, e, ← mul_inv_rev, mul_assoc, inv_mul_eq_one] at he
      exact he
    rw [← centralizer_closure, gen] at ht
    exact mem_center_iff.mpr fun g => mem_centralizer_iff.mp ht g (mem_top _)

/-- Vanishing at all sufficiently large prime coordinates. This is precisely the
preimage of the finite-support subgroup under diagonal word evaluation. -/
def tailKernel (k : ℕ) : Subgroup Words where
  carrier := {w | ∀ᶠ p : ℕ in atTop, p.Prime → PresentedGroup.mk (rels k p) w = 1}
  one_mem' := Eventually.of_forall fun _ _ => map_one _
  mul_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun p h hp => by rw [map_mul, h.1 hp, h.2 hp, one_mul]
  inv_mem' := by
    intro a ha
    exact Eventually.mono ha fun p h hp => by rw [map_inv, h hp, inv_one]

instance tail_normal (k : ℕ) : (tailKernel k).Normal where
  conj_mem := by
    intro a ha b
    exact Eventually.mono ha fun p h hp => by rw [map_mul, map_mul, h hp, mul_one, map_inv,
      mul_inv_cancel]

abbrev Diagonal (k : ℕ) := Words ⧸ tailKernel k

def TorsionFree (G : Type*) [Group G] : Prop := ∀ x : G, ∀ r : ℕ, 0 < r → x^r = 1 → x = 1

def LocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ F : Subgroup G, Group.FG F → Group.IsNilpotent F

theorem diagonal_torsionFree (k : ℕ) : TorsionFree (Diagonal k) := by
  intro x r hr h
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (tailKernel k) x
  rw [← map_pow] at h
  have hw := (QuotientGroup.eq_one_iff (N := tailKernel k) _).mp h
  apply (QuotientGroup.eq_one_iff _).mpr
  filter_upwards [show ∀ᶠ p : ℕ in atTop, p.Prime → PresentedGroup.mk (rels k p) (w^r) = 1
    from hw, eventually_gt_atTop r] with p hw' hpr hp
  specialize hw' hp
  rw [map_pow] at hw'
  by_contra hn
  have hd := orderOf_dvd_of_pow_eq_one hw'
  rw [prime_order hp (power_B _) hn] at hd
  exact hpr.not_ge (Nat.le_of_dvd hr hd)

theorem diagonal_law (k : ℕ) : Law k (Diagonal k) := by
  intro x y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (tailKernel k) x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (tailKernel k) y
  rw [← map_e]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Eventually.of_forall fun p _ => by rw [map_e, law_B k p]

theorem diagonal_not_nilpotent {k P : ℕ}
    (hi : ∀ p : ℕ, p.Prime → P < p → Infinite (B k p)) :
    ¬ Group.IsNilpotent (Diagonal k) := by
  intro hn
  obtain ⟨d,hd⟩ := nilpotent_iff_lowerCentralSeries.mp hn
  have ht : ∀ w : tests d, ∀ᶠ p : ℕ in atTop, p.Prime → PresentedGroup.mk (rels k p) w = 1 := by
    intro w
    have h := tests_lower (QuotientGroup.mk' (tailKernel k)) d w.property
    rw [hd, Subgroup.mem_bot] at h
    exact (QuotientGroup.eq_one_iff (N := tailKernel k) _).mp h
  have : Finite (tests d) := (tests_finite d).to_subtype
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_all.mpr ht)
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max N (P+1))
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hp
  have : Group.IsNilpotent (B k p) := generator_test d _ (PresentedGroup.mk_surjective _)
    (fun w hw => hN p h₁ ⟨w,hw⟩ pr)
  exact (hi p pr h₂).not_finite (nil_finite _ pr.pos inferInstance power_B)

theorem torsion_free_reduction {k P : ℕ}
    (hi : ∀ p : ℕ, p.Prime → P < p → Infinite (B k p)) :
    ∃ (G : Type) (_ : Group G) (z : Bool → G), closure (Set.range z) = ⊤ ∧
      TorsionFree G ∧ Law k G ∧ ¬ LocallyNilpotent G := by
  let q := QuotientGroup.mk' (tailKernel k)
  refine ⟨Diagonal k, inferInstance, q ∘ FreeGroup.of, ?_, diagonal_torsionFree k, diagonal_law k, ?_⟩
  · rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, Subgroup.map_top,
      MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
  · intro h
    have : Group.FG (Diagonal k) := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
    have : Group.IsNilpotent (⊤ : Subgroup (Diagonal k)) := h ⊤ inferInstance
    exact diagonal_not_nilpotent hi (Group.nilpotent_of_mulEquiv Subgroup.topEquiv)

end Engel
