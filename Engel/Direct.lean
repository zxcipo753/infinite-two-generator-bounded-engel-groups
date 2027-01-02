module

public import Engel.InfiniteCentral
public import Mathlib.Data.Finsupp.Basic

@[expose] public section

namespace Engel
open Subgroup Filter
open scoped Pointwise

variable {G : Type} [Group G] {p k : ℕ}

theorem independent_chain [Infinite G] (hp : p.Prime) (pw : ∀ x : G, x^p = 1)
    (law : Law k G) (F : Subgroup G) [Finite F] :
    ∃ (K : ℕ → Subgroup G) (a : ℕ → G), K 0 = F ∧
      ∀ i, a i ∈ centralizer (K i : Set G) ∧ a i ∉ K i ∧ K (i+1) = K i ⊔ zpowers (a i) := by
  let T := {H : Subgroup G // Finite H}
  have more (H : T) : ∃ x : G, x ∈ centralizer (H.val : Set G) ∧ x ∉ H.val := by
    have : Finite H.val := H.property
    have ih := infinite_centralizer hp pw law H.val
    exact Set.not_subset.mp (fun le => ih.not_finite
      ((Set.finite_coe_iff.mp H.property).subset le).to_subtype)
  choose a ha out using more
  let nextH (H : T) : T := ⟨H.val ⊔ zpowers (a H),by
    apply Set.finite_coe_iff.mpr
    rw [coe_mul_of_right_le_normalizer_left _ _ (zpowers_le.mpr (centralizer_le_normalizer _ (ha H)))]
    have fin : IsOfFinOrder (a H) := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,pw _⟩
    exact (Set.finite_coe_iff.mp H.property).mul (Set.finite_coe_iff.mp fin.finite_zpowers)⟩
  let chain (i : ℕ) : T := nextH^[i] ⟨F,inferInstance⟩
  refine ⟨fun i => (chain i).val,fun i => a (chain i),rfl,fun i => ⟨ha _,out _,?_⟩⟩
  dsimp only [chain]
  rw [Function.iterate_succ_apply']

namespace Series

abbrev Family (p : ℕ) := Multiplicative (ℕ →₀ ZMod p)

variable {F : Subgroup G} {K : ℕ → Subgroup G} {a : ℕ → G}

def partialProd (a : ℕ → G) (t : F × Family p) : ℕ → G
  | 0 => t.1.val
  | i+1 => partialProd a t i * a i ^ (t.2.toAdd i).val

theorem stabilizes (a : ℕ → G) (t : F × Family p) :
    ∃ x : G, ∀ᶠ i : ℕ in atTop, partialProd a t i = x := by
  obtain ⟨N,hN⟩ := t.2.toAdd.support.finite_toSet.bddAbove
  refine ⟨partialProd a t (N+1), eventually_atTop.mpr ⟨N+1,?_⟩⟩
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have zero : t.2.toAdd i = 0 := by
      by_contra hn
      exact (not_le_of_gt hi) (hN (Finsupp.mem_support_iff.mpr hn))
    rw [partialProd,zero,ZMod.val_zero,pow_zero,mul_one,ih]

noncomputable def value (a : ℕ → G) (t : F × Family p) : G :=
  Classical.choose (stabilizes a t)

theorem eventual (a : ℕ → G) (t : F × Family p) :
    ∀ᶠ i : ℕ in atTop, partialProd a t i = value a t :=
  Classical.choose_spec (stabilizes a t)

variable (start : K 0 = F)
  (step : ∀ i, a i ∈ centralizer (K i : Set G) ∧ a i ∉ K i ∧ K (i+1) = K i ⊔ zpowers (a i))
  (hp : p.Prime) (pw : ∀ x : G, x^p = 1)

include start step in
theorem partial_mem (t : F × Family p) (i : ℕ) : partialProd a t i ∈ K i := by
  induction i with
  | zero => rw [start]; exact t.1.property
  | succ i ih =>
    rw [partialProd, (step i).2.2]
    exact mul_mem_sup ih ((zpowers _).pow_mem (mem_zpowers _) _)

include step hp pw in
theorem order (i : ℕ) : orderOf (a i) = p :=
  prime_order hp (pw _) fun h => (step i).2.1 (h ▸ (K i).one_mem)

include start step hp pw in
theorem partial_mul (t u : F × Family p) (i : ℕ) :
    partialProd a (t*u) i = partialProd a t i * partialProd a u i := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction i with
  | zero => rfl
  | succ i ih =>
    have cm : Commute (partialProd a u i) (a i) :=
      mem_centralizer_iff.mp (step i).1 _ (partial_mem start step u i)
    have modp (n : ℕ) : a i ^ (n % p) = a i ^ n := by
      have h := pow_mod_orderOf (a i) n
      rwa [order step hp pw i] at h
    rw [partialProd,partialProd,partialProd,ih,Prod.snd_mul,toAdd_mul,
      Finsupp.add_apply,ZMod.val_add,modp,pow_add]
    rw [← mul_assoc, mul_assoc (partialProd a t i), (cm.pow_right _).eq, ← mul_assoc, mul_assoc _ (partialProd a u i)]

include start step hp pw in
theorem partial_trivial (t : F × Family p) (i : ℕ) (h : partialProd a t i = 1) :
    t.1 = 1 ∧ ∀ j < i, t.2.toAdd j = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  induction i with
  | zero => exact ⟨Subtype.ext h,fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ i ih =>
    rw [partialProd] at h
    have mem : a i ^ (t.2.toAdd i).val ∈ K i := by
      rw [← inv_eq_of_mul_eq_one_right h]
      exact (K i).inv_mem (partial_mem start step t i)
    have hi := order step hp pw i
    have one : a i ^ (t.2.toAdd i).val = 1 := by
      by_contra hn
      have hrev := cyclic_reverse hp hi ((zpowers _).pow_mem (mem_zpowers _) _) hn
      exact (step i).2.1 (zpowers_le.mpr mem hrev)
    have zero : t.2.toAdd i = 0 := by
      have hd := orderOf_dvd_of_pow_eq_one one
      rw [hi] at hd
      have eq := Nat.eq_zero_of_dvd_of_lt hd (ZMod.val_lt _)
      simpa using congrArg (fun m : ℕ => (m : ZMod p)) eq
    rw [one,mul_one] at h
    exact ⟨(ih h).1,fun j hj => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
      ((ih h).2 j) (fun e => e.symm ▸ zero)⟩

include start step hp pw in
theorem embedding :
    ∃ q : F × Family p →* G, Function.Injective q ∧ ∀ f : F, q (f,1) = f.val := by
  have mul (x y : F × Family p) : value a (x*y) = value a x * value a y := by
    obtain ⟨i,h,hx,hy⟩ := ((eventual a (x*y)).and ((eventual a x).and (eventual a y))).exists
    rw [← h, ← hx, ← hy, partial_mul start step hp pw]
  have base (f : F) : value a (f,(1 : Family p)) = f.val := by
    obtain ⟨i,hi⟩ := (eventual a (f,(1 : Family p))).exists
    rw [← hi]
    clear hi
    induction i with
    | zero => rfl
    | succ i ih => simp [partialProd,ih]
  let q : F × Family p →* G := { toFun := value a, map_one' := base 1, map_mul' := mul }
  refine ⟨q,?_,base⟩
  suffices ker : ∀ t, q t = 1 → t = 1 by
    intro x y h
    exact mul_inv_eq_one.mp (ker _ (by rw [map_mul,map_inv,h,mul_inv_cancel]))
  intro t ht
  have ev : ∀ᶠ i : ℕ in atTop, partialProd a t i = 1 :=
    (eventual a t).mono fun _ e => e.trans ht
  obtain ⟨i,hi⟩ := ev.exists
  refine Prod.ext (partial_trivial start step hp pw t i hi).1 (Multiplicative.toAdd.injective ?_)
  apply Finsupp.ext
  intro j
  obtain ⟨n,hn,hj⟩ := (ev.and (eventually_gt_atTop j)).exists
  exact (partial_trivial start step hp pw t n hn).2 j hj

end Series

theorem direct_sum [Infinite G] (hp : p.Prime) (pw : ∀ x : G, x^p = 1)
    (law : Law k G) (F : Subgroup G) [Finite F] :
    ∃ q : F × Multiplicative (ℕ →₀ ZMod p) →* G,
      Function.Injective q ∧ ∀ f : F, q (f,1) = f.val := by
  obtain ⟨K,a,h,s⟩ := independent_chain hp pw law F
  exact Series.embedding h s hp pw

end Engel
