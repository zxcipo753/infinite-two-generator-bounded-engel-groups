module

public import Engel.Basic
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

@[expose] public section

/-! The finite-subgroup hypotheses from Section 3.2 needed for the
normalizer and table arguments. We use left conjugators (invert the
paper's exponent to pass to its right action). -/
namespace Engel
open Subgroup

variable {G H M : Type} [Group G] [Group H] [Group M] {c p : ℕ}

def V (c p : ℕ) (G : Type) [Group G] : Prop :=
  Finite G ∧ (⊤ : Subgroup G).lowerCentralSeries c = ⊥ ∧ ∀ x : G, x^p = 1

def Old (f : H →* G) (S : Set G) : Prop :=
  ∃ F : Subgroup H, Finite F ∧ S ⊆ F.map f

/-- For an old subgroup the conjugation assertion can be applied to the
intersection of the image with its conjugate. Thus one lift suffices for
all pairs in a given finite subgroup. -/
structure Step (c p : ℕ) (f : H →* G) : Prop where
  onto : Function.Surjective f
  finite_groups : ∀ F : Subgroup G, Finite F → V c p F
  embeds : ∀ F : Subgroup H, Finite F → Set.InjOn f F
  marked : ∀ F : Subgroup H, Finite F → ∀ g : G, ∃ h : H,
    ∀ x ∈ F, ∀ y ∈ F, g * f x * g⁻¹ = f y → h * x * h⁻¹ = y
  apex : ∀ S : Subgroup G, Finite S → ¬ Old f S → ∃ Q : Subgroup G,
    Finite Q ∧ S ≤ Q ∧
    (∀ A : Set G, A ⊆ Q → ∀ g : G, (∀ x ∈ A, g * x * g⁻¹ ∈ Q) → g ∉ Q → Old f A) ∧
    ((∃ K : Subgroup G, Old f K ∧ ∀ x ∈ Q, Old f {x} → x ∈ K) ∨
     (∃ r : Q →* G, Old f (Set.range r) ∧ ∀ A : Set G, A ⊆ Q → Old f A →
       ∃ g : G, ∀ x : Q, x.val ∈ A → r x = g * x.val * g⁻¹))

inductive History (c p : ℕ) : (G : Type) → [Group G] → Prop where
  | start {G : Type} [Group G] : (∀ x : G, IsOfFinOrder x → x = 1) → History c p G
  | next {H G : Type} [Group H] [Group G] (f : H →* G) :
    History c p H → Step c p f → History c p G

/-- Section 3.2 places no bound on the rank of the initial free group. -/
theorem free_group_history (α : Type) : History c p (FreeGroup α) := by
  apply History.start
  intro x hx
  obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  apply IsMulTorsionFree.eq_of_pow_eq_pow_of_commute hn.ne' (Commute.one_right _)
  rw [h,one_pow]

theorem free_finite_trivial (tf : ∀ x : G, IsOfFinOrder x → x = 1)
    (F : Subgroup G) [Finite F] (x : F) : x.val = 1 :=
  tf _ (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨Nat.card F,Nat.card_pos,congrArg F.subtype (show x^Nat.card F = 1 from pow_card_eq_one')⟩)

theorem old_conj {f : H →* G} (hf : Function.Surjective f) {S T : Set G}
    (h : Old f S) (g : G) (hg : ∀ x ∈ T, g*x*g⁻¹ ∈ S) : Old f T := by
  obtain ⟨F,hF,hs⟩ := h
  obtain ⟨u,rfl⟩ := hf g
  refine ⟨F.map (MulAut.conj u⁻¹).toMonoidHom, ?_, ?_⟩
  · exact ((Set.finite_coe_iff.mp hF).image _).to_subtype
  intro x hx
  obtain ⟨y,hy,he⟩ := hs (hg x hx)
  refine ⟨_, ⟨y,hy,rfl⟩, ?_⟩
  change f (u⁻¹ * y * (u⁻¹)⁻¹) = x
  rw [map_mul, map_mul, he, inv_inv, map_inv]
  group

theorem normalizes_finite (F : Subgroup G) [Finite F] (g : G)
    (h : ∀ x ∈ F, g * x * g⁻¹ ∈ F) : g ∈ normalizer (F : Set G) := by
  let t : F → F := fun x => ⟨_, h _ x.property⟩
  have ht : Function.Injective t := fun _ _ he =>
    Subtype.ext ((MulAut.conj g).injective (congrArg Subtype.val he))
  apply mem_normalizer_iff.mpr
  intro x
  refine ⟨h x, fun hx => ?_⟩
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective ht ⟨_,hx⟩
  exact ((MulAut.conj g).injective (congrArg Subtype.val hy) : y.val = x) ▸ y.property

/-- Lemma 3.4. One subgroup works simultaneously for all normalizer actions. -/
theorem normalizer_actions (hist : History c p G) (F : Subgroup G) [Finite F] :
    ∃ P : Subgroup G, V c p P ∧ F ≤ P ∧ ∀ g ∈ normalizer (F : Set G),
      ∃ u ∈ P, ∀ x ∈ F, u*x*u⁻¹ = g*x*g⁻¹ := by
  induction hist with
  | start tf =>
    have : Subsingleton F := ⟨fun x y =>
      Subtype.ext ((free_finite_trivial tf F x).trans (free_finite_trivial tf F y).symm)⟩
    refine ⟨F, ⟨inferInstance, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩,
      le_rfl, fun g _ => ⟨1,F.one_mem,?_⟩⟩
    intro x hx
    rw [show x = 1 from free_finite_trivial tf F ⟨x,hx⟩]
    simp
  | @next H G _ _ f _ st ih =>
    by_cases ho : Old f F
    · obtain ⟨K,hK,hsub⟩ := ho
      let L : Subgroup H := K ⊓ F.comap f
      have hl : Finite L := ((Set.finite_coe_iff.mp hK).subset
        (show (L : Set H) ⊆ K from fun _ hx => hx.1)).to_subtype
      obtain ⟨P,hP,hle,hact⟩ := ih L
      have hfin : Finite (P.map f) := ((Set.finite_coe_iff.mp hP.1).image f).to_subtype
      have lift (x : G) (hx : x ∈ F) : ∃ y ∈ L, f y = x := by
        obtain ⟨y,hy,rfl⟩ := hsub hx
        exact ⟨y,⟨hy,hx⟩,rfl⟩
      refine ⟨P.map f,st.finite_groups _ hfin,?_,?_⟩
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := lift x hx
        exact ⟨y,hle hy,rfl⟩
      intro g hg
      obtain ⟨t,ht⟩ := st.marked L hl g
      have hm (x : H) (hx : x ∈ L) : t*x*t⁻¹ ∈ L ∧ f (t*x*t⁻¹) = g*f x*g⁻¹ := by
        obtain ⟨y,hy,he⟩ := lift _ ((mem_normalizer_iff.mp hg (f x)).mp hx.2)
        rw [ht x hx y hy he.symm]
        exact ⟨hy,he⟩
      obtain ⟨u,hu,he⟩ := hact t (normalizes_finite L t fun x hx => (hm x hx).1)
      refine ⟨f u, ⟨u,hu,rfl⟩, fun x hx => ?_⟩
      obtain ⟨y,hy,rfl⟩ := lift x hx
      rw [← map_inv, ← map_mul, ← map_mul, he y hy, (hm y hy).2]
    · obtain ⟨Q,hQ,hF,unique,_⟩ := st.apex F inferInstance ho
      refine ⟨Q,st.finite_groups _ hQ,hF,fun g hg => ⟨g,?_,fun _ _ => rfl⟩⟩
      exact by_contra fun hn => ho (unique F hF g
        (fun x hx => hF ((mem_normalizer_iff.mp hg x).mp hx)) hn)

end Engel
