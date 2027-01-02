module

public import Engel.Consequences

@[expose] public section

/-! The actual reduced product over all primes greater than P. -/
namespace Engel
open Subgroup Filter

abbrev LargePrime (P : ℕ) := {p : ℕ // p.Prime ∧ P < p}

variable {P k b : ℕ} {d : Scales}
variable {I : Type} (G : I → Type) [∀ i, Group (G i)]

def finiteSupport : Subgroup (∀ i, G i) where
  carrier := {x : ∀ i, G i | ∀ᶠ i : I in cofinite, x i = (1 : G i)}
  one_mem' := by
    change ∀ᶠ i : I in cofinite, (1 : G i) = 1
    exact Eventually.of_forall (fun _ => rfl)
  mul_mem' := by
    intro x y hx hy
    change ∀ᶠ i in cofinite, x i = 1 at hx
    change ∀ᶠ i in cofinite, y i = 1 at hy
    change ∀ᶠ i in cofinite, x i * y i = 1
    filter_upwards [hx,hy] with i a b
    rw [a,b,one_mul]
  inv_mem' := by
    intro x hx
    change ∀ᶠ i in cofinite, x i = 1 at hx
    change ∀ᶠ i in cofinite, (x i)⁻¹ = 1
    exact hx.mono fun i e => by rw [e,inv_one]

instance support_normal : (finiteSupport G).Normal where
  conj_mem := by
    intro x hx g
    change ∀ᶠ i in cofinite, x i = 1 at hx
    change ∀ᶠ i in cofinite, g i * x i * (g i)⁻¹ = 1
    exact hx.mono fun i h => by rw [h,mul_one,mul_inv_cancel]

abbrev Reduced := (∀ i, G i) ⧸ finiteSupport G

variable {G}

def diagonalMap (π : ∀ i, Words →* G i) : Words →* Reduced G :=
  (QuotientGroup.mk' (finiteSupport G)).comp (MonoidHom.pi π)

theorem diagonal_eq (π : ∀ i, Words →* G i) (x : Words) :
    diagonalMap π x = 1 ↔ ∀ᶠ i in cofinite, π i x = 1 :=
  QuotientGroup.eq_one_iff (N := finiteSupport G) (MonoidHom.pi π x)

theorem generated_range (π : ∀ i, Words →* G i) :
    closure (Set.range (diagonalMap π ∘ FreeGroup.of)) = (diagonalMap π).range := by
  rw [Set.range_comp,← MonoidHom.map_closure,FreeGroup.closure_range_of,Subgroup.map_top]

theorem large_except (P r : ℕ) : ∀ᶠ p : LargePrime P in cofinite, r < p.val := by
  change {p : LargePrime P | ¬ r < p.val}.Finite
  exact ((Set.finite_Iic r).preimage Subtype.val_injective.injOn).subset
    (fun _ h => le_of_not_gt h)

theorem large_infinite (P : ℕ) : Infinite (LargePrime P) := by
  by_contra! fin
  let := Fintype.ofFinite (LargePrime P)
  let z := Finset.univ.sup (fun p : LargePrime P => p.val)
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max z P + 1)
  let q : LargePrime P := ⟨p,pr,lt_of_le_of_lt (le_max_right _ _) hp⟩
  have le : p ≤ z := Finset.le_sup (f := fun a : LargePrime P => a.val) (Finset.mem_univ q)
  exact (lt_of_le_of_lt (le_max_left _ _) hp).not_ge le

theorem reduced_torsionFree {Y : LargePrime P → Type} [∀ i, Group (Y i)]
    (pow : ∀ p, ∀ x : Y p, x^p.val = 1) : TorsionFree (Reduced Y) := by
  intro x r hr h
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective (finiteSupport Y) x
  rw [← map_pow] at h
  have ev : ∀ᶠ p in cofinite, (w^r) p = 1 := (QuotientGroup.eq_one_iff _).mp h
  apply (QuotientGroup.eq_one_iff _).mpr
  change ∀ᶠ p in cofinite, w p = 1
  filter_upwards [ev,large_except P r] with p e hp
  rw [Pi.pow_apply] at e
  by_contra hn
  have div := orderOf_dvd_of_pow_eq_one e
  rw [prime_order p.property.1 (pow p _) hn] at div
  exact hp.not_ge (Nat.le_of_dvd hr div)

def primeMap (s : ∀ p : LargePrime P, MarkedSequence d p.val b) :=
  diagonalMap (fun p => QuotientGroup.mk' (s p).kernel)

theorem prime_relation (s : ∀ p : LargePrime P, MarkedSequence d p.val b) (x : Words) :
    (primeMap s).rangeRestrict x = 1 ↔
      ∀ᶠ p in cofinite, QuotientGroup.mk' (s p).kernel x = 1 := by
  rw [← diagonal_eq (fun p => QuotientGroup.mk' (s p).kernel)]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem perfect_all_primes (s : ∀ p : LargePrime P, MarkedSequence d p.val b)
    (hk : d.index ≤ k) :
    let R := (primeMap s).range
    closure (Set.range ((primeMap s).rangeRestrict ∘ FreeGroup.of)) = ⊤ ∧
    Infinite R ∧ TorsionFree R ∧ Law k R ∧ Group.IsPerfect R ∧ ¬ LocallyNilpotent R := by
  let R := (primeMap s).range
  let q := (primeMap s).rangeRestrict
  have onto : Function.Surjective q := MonoidHom.rangeRestrict_surjective _
  have tf : TorsionFree R := by
    have h := reduced_torsionFree (Y := fun p => (s p).Limit) (fun p => (s p).limit_power)
    exact fun x r hr hx => Subtype.ext (h x.val r hr (congrArg Subtype.val hx))
  have perf : Group.IsPerfect R := initial_perfect q onto (b := b)
    (fun i => (prime_relation s _).mpr (Eventually.of_forall fun p => (s p).limit_relations i))
  have inf : Infinite R := by
    constructor
    intro fin
    have vanish (x : R) : x = 1 := tf x (Nat.card R) Nat.card_pos pow_card_eq_one'
    have both : ∀ᶠ p in cofinite, ∀ i : Bool,
        QuotientGroup.mk' (s p).kernel (FreeGroup.of i) = 1 :=
      eventually_all.mpr (fun _ => (prime_relation s _).mp (vanish _))
    have := large_infinite P
    obtain ⟨p,hp⟩ := both.exists
    have zero : QuotientGroup.mk' (s p).kernel = 1 := FreeGroup.ext_hom _ _ hp
    have : Subsingleton (s p).Limit := by
      constructor
      intro x y
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (s p).kernel x
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (s p).kernel y
      rw [zero]
      rfl
    exact (s p).infinite_limit.not_finite inferInstance
  refine ⟨marked_generators q onto,inf,tf,?_,perf,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    rw [← map_e]
    exact (prime_relation s _).mpr (Eventually.of_forall fun p => by
      rw [map_e,(s p).limit_law hk])
  intro localNil
  have : Group.FG R := Group.fg_of_surjective onto
  have : Group.IsNilpotent (⊤ : Subgroup R) := localNil ⊤ inferInstance
  exact Group.IsPerfect.not_isNilpotent R (Group.nilpotent_of_mulEquiv Subgroup.topEquiv)

theorem prime_covers {M : Type} [Group M] [Group.IsFinitelyPresented M]
    (s : ∀ p : LargePrime P, MarkedSequence d p.val b)
    (f : M →* (primeMap s).range) (hf : Function.Surjective f) :
    ∀ᶠ p in cofinite, ∀ᶠ j in atTop,
      ∃ u : M →* ((s p).Y j).G, Function.Surjective u := by
  have h := cover_eventually cofinite (fun p => QuotientGroup.mk' (s p).kernel)
    (fun _ => QuotientGroup.mk'_surjective _) (primeMap s).rangeRestrict
    (MonoidHom.rangeRestrict_surjective _) (fun x => (prime_relation s x).mp) f hf
  filter_upwards [h] with p hp
  obtain ⟨q,hq⟩ := hp
  exact stage_cover (s p) q hq

end Engel
