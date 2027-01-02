module

public import Engel.VertexDescent

@[expose] public section

namespace Engel
open Subgroup NC SemidirectProduct

/-- The three reflected-path tests for a finite chain of epimorphisms.
All data are restricted to indices strictly below n. The first conclusion
uses exactly the image of the finite interval of exponents. -/
theorem finite_chain_tests (s : Size) (G : ℕ → Type) [∀ i, Group (G i)] (n : ℕ)
    (start : ∀ a : G 0, IsOfFinOrder a → a = 1)
    (f : ∀ i, G i →* G (i+1))
    (X : ℕ → Type) [∀ i, MulAction (G (i+1)) (X i)]
    (onto : ∀ i < n, Function.Surjective (f i))
    (embeds : ∀ i < n, ∀ F : Subgroup (G i), Finite F → Set.InjOn (f i) F)
    (marking : ∀ i < n, ∀ K L : Subgroup (G i), Finite K → Finite L → ∀ g : G (i+1),
      (∀ x ∈ K, g*f i x*g⁻¹ ∈ L.map (f i)) →
      ∃ h : G i, ∀ x ∈ K, ∀ y ∈ L, g*f i x*g⁻¹ = f i y → h*x*h⁻¹ = y)
    (birth : ∀ i < n, ∀ F : Subgroup (G (i+1)), Finite F →
      (¬ ∃ K : Subgroup (G i), Finite K ∧ ∃ g : G (i+1),
        (K.map (f i)).map (MulAut.conj g).toMonoidHom = F) →
      ∃! v : X i, ∀ x ∈ F, x • v = v)
    (groups : ∀ i < n, ∀ v : X i, V s.c s.p (MulAction.stabilizer (G (i+1)) v))
    (models : ∀ i < n, ∀ v : X i, let Q := MulAction.stabilizer (G (i+1)) v
      (∃ K : Subgroup (G (i+1)), K ≤ Q ∧ ∀ B : Subgroup (G (i+1)),
        B ≤ Q → (Old (f i) B ↔ B ≤ K)) ∨
      ∃ (K : Type) (_ : Group K) (_ : Finite K) (α : Cp s →* MulAut K)
        (e : PairQ s α ≃* Q) (w : G (i+1)),
        (∀ k : K, w*(e (inl k)).val*w⁻¹ = (e (inl k)).val) ∧
        w*(e (inr (gen s true))).val*w⁻¹ = (e (inr (gen s false))).val ∧
        ∀ B : Subgroup (PairQ s α),
          Old (f i) (B.map (Q.subtype.comp e.toMonoidHom)) ↔
          ∃ u, AxisGen s u ∧ ∀ x ∈ B, x.right ∈ zpowers u) :
    (∀ g h : G n, let H := closure (orbit g h '' Set.Iic (s.c+1))
      Finite H → h ∈ normalizer (H : Set (G n))) ∧
    (∀ (a b t : G n) (k : ℕ) (F : Subgroup (G n)), Finite F →
      t ∈ prefixTest F a b (k+1) →
      ∃ (P : Type) (_ : Group P) (φ : spanMarks (pos a b t k) →* P) (A B T : P),
        V s.c s.p P ∧ FaithfulOn (classes k) (mark (pos a b t k)) φ ∧
        ∀ i, φ (mark (pos a b t k) i) = pos A B T k i) ∧
    ∀ (F : Subgroup (G n)), Finite F → ∀ (a b : G n) (r : ℕ), 3*s.c ≤ r →
      prefixTest F a b r = prefixTest F a b (3*s.c) ∧
      a ∈ normalizer (prefixTest F a b r : Set (G n)) ∧
      ∀ j ≥ s.c, W a b j ∈ normalizer (prefixTest F a b r : Set (G n)) ∧
        ∀ t ∈ prefixTest F a b r, right t (W a b j) = right t a := by
  have all (i : ℕ) (hi : i ≤ n) : History s.c s.p (G i) := by
    induction i with
    | zero => exact first_history start
    | succ i ih =>
      have prev := ih (by omega)
      exact History.next (f i) prev (vertex_step s _ prev (onto i hi)
        (embeds i hi) (marking i hi) (birth i hi) (groups i hi) (models i hi))
  have hist := all n le_rfl
  refine ⟨?_,?_,fun F _ => saturation hist s.two F⟩
  · intro g h
    have eq : orbit g h '' Set.Iic (s.c+1) = Set.range (window g h s.c) := by
      ext x
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨j,by rw [window,min_eq_left (show j ≤ s.c+1 from hj)]⟩
      rintro ⟨j,rfl⟩
      exact ⟨_,min_le_right j (s.c+1),rfl⟩
    rw [eq]
    intro H fin
    exact one_letter hist g h
  intro a b t k F fin ht
  have sub : spanMarks (pos a b t k) ≤ F := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact (test_marks F a b t k).mp ht i
  have : Finite (spanMarks (pos a b t k)) := Finite.of_injective _ (inclusion_injective sub)
  exact four_positions hist a b t k

end Engel
