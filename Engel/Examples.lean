module

public import Engel.MarkedLimit
public import Engel.Scale

@[expose] public section

namespace Engel
open Filter Subgroup

variable {d : Scales} {b k P : ℕ}

theorem perfect_diagonal {G : ℕ → Type} [∀ i, Group (G i)]
    (π : ∀ i, Words →* G i) (onto : ∀ i, Function.Surjective (π i))
    (inf : ∀ i, Infinite (G i)) (law : ∀ i, Law k (G i))
    (rel : ∀ i j, π i (initial j b) = 1)
    (pr : ∀ i, ∃ p : ℕ, p.Prime ∧ i < p ∧ ∀ x : G i, x^p = 1) :
    let H := Words ⧸ eventualKernel π
    closure (Set.range (QuotientGroup.mk' (eventualKernel π) ∘ FreeGroup.of)) = ⊤ ∧
    Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H := by
  let H := Words ⧸ eventualKernel π
  let q := QuotientGroup.mk' (eventualKernel π)
  have hq := QuotientGroup.mk'_surjective (eventualKernel π)
  have hi : Infinite H := by
    constructor
    intro h
    obtain ⟨i,fi⟩ := (finite_collapse π onto q hq (fun _ e =>
      (QuotientGroup.eq_one_iff _).mp e)).exists
    exact (inf i).not_finite fi
  have hp : Group.IsPerfect H := initial_perfect q hq (b := b) (fun j =>
    (QuotientGroup.eq_one_iff _).mpr (Eventually.of_forall fun i => rel i j))
  refine ⟨marked_generators q hq,hi,?_,?_,hp,?_⟩
  · intro x r hr hx
    obtain ⟨w,rfl⟩ := hq x
    rw [← map_pow] at hx
    have hw : ∀ᶠ i in atTop, π i (w^r) = 1 := (QuotientGroup.eq_one_iff _).mp hx
    apply (QuotientGroup.eq_one_iff _).mpr
    filter_upwards [eventually_ge_atTop r,hw] with i hri h
    obtain ⟨p,hp,hip,pw⟩ := pr i
    by_contra hn
    rw [map_pow] at h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [prime_order hp (pw _) hn] at hd
    exact hip.not_ge ((Nat.le_of_dvd hr hd).trans hri)
  · intro x y
    obtain ⟨u,rfl⟩ := hq x
    obtain ⟨v,rfl⟩ := hq y
    rw [← map_e]
    exact (QuotientGroup.eq_one_iff _).mpr
      (Eventually.of_forall fun i => by rw [map_e,law i])
  · intro h
    have : Group.FG H := Group.fg_of_surjective hq
    have : Group.IsNilpotent (⊤ : Subgroup H) := h ⊤ inferInstance
    exact Group.IsPerfect.not_isNilpotent H (Group.nilpotent_of_mulEquiv Subgroup.topEquiv)

theorem perfect_example (hk : d.index ≤ k)
    (build : ∀ p : ℕ, p.Prime → P < p → Nonempty (MarkedSequence d p b)) :
    ∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H := by
  choose p big prime using fun i : ℕ => Nat.exists_infinite_primes (max P i + 1)
  have above (i : ℕ) : P < p i := lt_of_le_of_lt (le_max_left _ _) (big i)
  let s (i : ℕ) := Classical.choice (build _ (prime i) (above i))
  let q (i : ℕ) := QuotientGroup.mk' (s i).kernel
  exact ⟨_,inferInstance,_,perfect_diagonal q (fun _ => QuotientGroup.mk'_surjective _)
    (fun i => (s i).infinite_limit) (fun i => (s i).limit_law hk)
    (fun i => (s i).limit_relations)
    (fun i => ⟨p i,prime i,lt_of_le_of_lt (le_max_right _ _) (big i),(s i).limit_power⟩)⟩

namespace Bounds

theorem prime_conclusion {p : ℕ} (hp : p.Prime) (hk : n F ≤ k)
    (s : MarkedSequence scales p (blocks F)) (hL : s.Later) :
    Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = p := by
  have h := comparison.1.le.trans hk
  have hi := s.infinite_presented h
  exact ⟨hi,exact_exponent hp power_B,s.presented_classes hL hp h,s.simple hp h⟩

theorem positive (f : ℕ) : 0 < n f := Nat.add_pos_right _ (by decide : 0 < 2)

theorem main
    (build : ∀ p : ℕ, p.Prime → Bounds.P F < p →
      ∃ s : MarkedSequence scales p (blocks F), s.Later) :
    ∃ k : ℕ, 0 < k ∧ ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = p := by
  refine ⟨n F, positive F,?_⟩
  intro p hp h
  obtain ⟨s,hL⟩ := build _ hp (comparison.2.2.trans h)
  exact prime_conclusion hp le_rfl s hL

theorem torsion_free (hk : n F ≤ k)
    (build : ∀ p : ℕ, p.Prime → Bounds.P F < p → Nonempty (MarkedSequence scales p (blocks F))) :
    ∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H :=
  perfect_example (comparison.1.le.trans hk) build

end Bounds
end Engel
