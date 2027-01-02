module

public import Engel.History

@[expose] public section

/-! A version of the normalizer lemma independent of the port models.
Only normalizer maps have to lift. There is no assumption on changes of
marking between distinct groups or on their simultaneous retractions. -/
namespace Engel
open Subgroup

variable {G : Type} [Group G] {X : Type} [MulAction G X]

theorem unique_fixer_normalizer (F : Subgroup G) (v : X)
    (fix : ∀ x ∈ F, x • v = v)
    (unique : ∀ w : X, (∀ x ∈ F, x • w = w) → w = v) :
    normalizer (F : Set G) ≤ MulAction.stabilizer G v := by
  intro g hg
  apply unique
  intro x hx
  have p := fix _ ((mem_normalizer_iff.mp ((normalizer (F : Set G)).inv_mem hg) x).mp hx)
  rw [inv_inv,mul_smul,mul_smul,inv_smul_eq_iff] at p
  exact p

/-- A finite chain starting with any torsion-free group. New finite
subgroups have a unique fixed vertex for the action at that step.
There is no class or exponent assumption at intermediate stages. -/
theorem normalizer_descent (G : ℕ → Type) [∀ i, Group (G i)]
    (f : ∀ i, G i →* G (i+1)) (X : ℕ → Type) [∀ i, MulAction (G (i+1)) (X i)]
    (start : ∀ a : G 0, IsOfFinOrder a → a = 1)
    (n : ℕ)
    (finite : ∀ i < n, ∀ v : X i, Finite (MulAction.stabilizer (G (i+1)) v))
    (new : ∀ i < n, ∀ F : Subgroup (G (i+1)), Finite F →
      (¬ ∃ K : Subgroup (G i), Finite K ∧ K.map (f i) = F) →
      ∃! v : X i, ∀ x ∈ F, x • v = v)
    (lift : ∀ i < n, ∀ K : Subgroup (G i), Finite K →
      ∀ g ∈ normalizer (K.map (f i) : Set (G (i+1))),
      ∃ a ∈ normalizer (K : Set (G i)), ∀ x ∈ K, f i (a*x*a⁻¹) = g*f i x*g⁻¹)
    (F : Subgroup (G n)) (fin : Finite F) :
    ∃ P : Subgroup (G n), Finite P ∧ F ≤ P ∧ P ≤ normalizer (F : Set (G n)) ∧
      ∀ g ∈ normalizer (F : Set (G n)), ∃ u ∈ P, ∀ x ∈ F, u*x*u⁻¹ = g*x*g⁻¹ := by
  induction n with
  | zero =>
    refine ⟨F,fin,le_rfl,le_normalizer,fun _ _ => ⟨1,one_mem _,?_⟩⟩
    intro x hx
    have a : x = 1 := start x (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨Nat.card F,Nat.card_pos,congrArg F.subtype (show (⟨x,hx⟩ : F)^Nat.card F = 1 from pow_card_eq_one')⟩)
    simp [a]
  | succ n ih =>
    by_cases old : ∃ K : Subgroup (G n), Finite K ∧ K.map (f n) = F
    · obtain ⟨K,hK,rfl⟩ := old
      obtain ⟨Q,hQ,sub,norm,rep⟩ := ih
        (fun i hi => finite i (by omega)) (fun i hi => new i (by omega))
        (fun i hi => lift i (by omega)) K hK
      refine ⟨Q.map (f n),((Set.finite_coe_iff.mp hQ).image _).to_subtype,
        map_mono sub,?_,?_⟩
      · rintro _ ⟨a,ha,rfl⟩
        apply normalizes_finite
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨_,(mem_normalizer_iff.mp (norm ha) x).mp hx,by rw [map_mul,map_mul,map_inv]⟩
      intro g hg
      obtain ⟨a,ha,act⟩ := lift n (by omega) K hK g hg
      obtain ⟨u,hu,eq⟩ := rep a ha
      refine ⟨_,mem_map_of_mem (f n) hu,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      rw [← map_inv,← map_mul,← map_mul,eq x hx,act x hx]
    obtain ⟨v,hv,uniq⟩ := new n (by omega) F fin old
    have := finite n (by omega) v
    exact ⟨_,Finite.of_injective _ (inclusion_injective (unique_fixer_normalizer F v hv uniq)),
      le_normalizer,le_rfl,fun g hg => ⟨g,hg,fun _ _ => rfl⟩⟩

/-- Normalizer actions in a single member of the variety. The lift
assumption refers only to elements inducing automorphisms, and uses
conjugation as a map on the specified finite subgroup. -/
theorem normalizer_at {c p : ℕ} (G : ℕ → Type) [∀ i, Group (G i)]
    (f : ∀ i, G i →* G (i+1)) (X : ℕ → Type) [∀ i, MulAction (G (i+1)) (X i)]
    (start : ∀ a : G 0, IsOfFinOrder a → a = 1)
    (n : ℕ)
    (finite : ∀ i < n, ∀ v : X i, Finite (MulAction.stabilizer (G (i+1)) v))
    (new : ∀ i < n, ∀ F : Subgroup (G (i+1)), Finite F →
      (¬ ∃ K : Subgroup (G i), Finite K ∧ K.map (f i) = F) →
      ∃! v : X i, ∀ x ∈ F, x • v = v)
    (marked : ∀ i < n, ∀ K : Subgroup (G i), Finite K →
      ∀ g : G (i+1), (∀ x ∈ K, g*f i x*g⁻¹ ∈ K.map (f i)) →
      ∃ a : G i, ∀ x ∈ K, ∀ y ∈ K, g*f i x*g⁻¹ = f i y → a*x*a⁻¹ = y)
    (variety : ∀ P : Subgroup (G n), Finite P → V c p P)
    (F : Subgroup (G n)) (fin : Finite F) :
    ∃ P : Subgroup (G n), V c p P ∧ F ≤ P ∧ P ≤ normalizer (F : Set (G n)) ∧
      ∀ g ∈ normalizer (F : Set (G n)), ∃ u ∈ P, ∀ x ∈ F, u*x*u⁻¹ = g*x*g⁻¹ := by
  have lift (i : ℕ) (hi : i < n) (K : Subgroup (G i)) (hK : Finite K)
      (g : G (i+1)) (hg : g ∈ normalizer (K.map (f i) : Set (G (i+1)))) :
      ∃ a ∈ normalizer (K : Set (G i)), ∀ x ∈ K, f i (a*x*a⁻¹) = g*f i x*g⁻¹ := by
    have act (x : G i) (hx : x ∈ K) := (mem_normalizer_iff.mp hg (f i x)).mp
      (mem_map_of_mem (f i) hx)
    obtain ⟨a,ha⟩ := marked i hi K hK g act
    have pair (x : G i) (hx : x ∈ K) : a*x*a⁻¹ ∈ K ∧ f i (a*x*a⁻¹) = g*f i x*g⁻¹ := by
      obtain ⟨y,hy,e⟩ := act x hx
      rw [ha x hx y hy e.symm]
      exact ⟨hy,e⟩
    exact ⟨a,normalizes_finite K a (fun x hx => (pair x hx).1),fun x hx => (pair x hx).2⟩
  obtain ⟨P,hP,r⟩ := normalizer_descent G f X start n finite new lift F fin
  exact ⟨P,variety P hP,r⟩

end Engel
