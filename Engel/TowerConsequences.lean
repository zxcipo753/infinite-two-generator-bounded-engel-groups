module

public import Engel.EngelGroups
public import Engel.ApexConsequences
public import Engel.FiniteChain

@[expose] public section

namespace Engel
open Subgroup NC Bounds

namespace FillingTower
variable {u b : ℕ} {r : Size} {d : Scales} (C : FillingTower u b r d)

theorem normalizers (i : ℕ) (F : Subgroup (C.stage i).Y.G) [Finite F] :
    ∃ P : Subgroup (C.stage i).Y.G, V r.c r.p P ∧ F ≤ P ∧
      ∀ g ∈ normalizer (F : Set (C.stage i).Y.G),
        ∃ w ∈ P, ∀ x ∈ F, w*x*w⁻¹ = g*x*g⁻¹ :=
  normalizer_actions (C.stage i).retained.history F

theorem single_window (i : ℕ) (g h : (C.stage i).Y.G)
    [Finite (spanMarks (window g h r.c))] :
    h ∈ normalizer (spanMarks (window g h r.c) : Set (C.stage i).Y.G) :=
  one_letter (C.stage i).retained.history g h

theorem path_model (i : ℕ) (a h t : (C.stage i).Y.G) (k : ℕ)
    (F : Subgroup (C.stage i).Y.G) [Finite F] (ht : t ∈ prefixTest F a h (k+1)) :
    ∃ (P : Type) (_ : Group P) (φ : spanMarks (pos a h t k) →* P) (A B T : P),
      V r.c r.p P ∧ FaithfulOn (classes k) (mark (pos a h t k)) φ ∧
      ∀ j, φ (mark (pos a h t k) j) = pos A B T k j := by
  have sub : spanMarks (pos a h t k) ≤ F := by
    apply (closure_le _).mpr
    rintro _ ⟨j,rfl⟩
    exact (test_marks F a h t k).mp ht j
  have : Finite (spanMarks (pos a h t k)) := Finite.of_injective _ (inclusion_injective sub)
  exact four_positions (C.stage i).retained.history a h t k

theorem saturated (i : ℕ) (F : Subgroup (C.stage i).Y.G) [Finite F]
    (a h : (C.stage i).Y.G) (n : ℕ) (hn : 3*r.c ≤ n) :
    prefixTest F a h n = prefixTest F a h (3*r.c) ∧
    a ∈ normalizer (prefixTest F a h n : Set (C.stage i).Y.G) ∧
    ∀ j ≥ r.c, W a h j ∈ normalizer (prefixTest F a h n : Set (C.stage i).Y.G) ∧
      ∀ t ∈ prefixTest F a h n, right t (W a h j) = right t a :=
  saturation (C.stage i).retained.history r.two F a h n hn

theorem rotation_bound (i : ℕ) (v : (C.arrow i).cone.nodes)
    (a h : (C.stage (i+1)).Y.G) (inf : ¬ IsOfFinOrder a) :
    ¬ ∀ j < 8, rotation a h j • v.val = v.val ∧ ¬ Old (C.arrow i).f {rotation a h j} := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  exact ((C.arrow i).cone.node_conclusions (by linarith [finite_scale u]) (C.compatible i)
    (C.arrow i).lengths (C.stage i).retained.history
    (C.stage i).geom.segments (C.stage i).geom.hyperbolic
    (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic v).2.1 a h inf

theorem exterior_marks (i : ℕ) {z : ℕ} (low : 10^15 ≤ z) (high : z ≤ 10^29)
    (T : Set (C.stage i).Y.G) (fin : Finite (closure T)) (x : (C.arrow i).cone.V)
    (ext : (C.arrow i).cone.outside z ((C.arrow i).cone.project x))
    (move : ∀ a ∈ T, (C.stage (i+1)).Y.disp ((C.arrow i).f a)
      ((C.arrow i).cone.project x) ≤ 5*z) :
    ∃ l : T → (C.stage i).Y.G, (∀ a, (C.arrow i).f (l a) = (C.arrow i).f a.val ∧
      dist x (l a • x) = (C.stage (i+1)).Y.disp ((C.arrow i).f a.val)
        ((C.arrow i).cone.project x)) ∧
      Finite (closure (Set.range l)) ∧ ∃ t : (C.stage i).Y.G, ∀ a : T, t*a.val*t⁻¹ = l a := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  exact (C.arrow i).cone.lift_generators (by linarith [finite_scale u]) low high
    (fun v => (C.arrow i).cone.model_of_compatible v (C.compatible i v)) (C.arrow i).lengths
    (C.stage i).geom.segments (C.stage i).geom.hyperbolic
    (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic T fin x ext move

theorem string_lifts (i : ℕ) (a h : (C.stage (i+1)).Y.G) (k : ℕ)
    (short : ∀ j ≤ k, ¬ (C.stage (i+1)).Y.elementary a (W a h j) ∧
      (C.stage (i+1)).Y.energy a (W a h j) ≤ 10^27) :
    ∃ x y, (C.arrow i).f x = a ∧ (C.arrow i).f y = h ∧
      (IsOfFinOrder x → IsConj a h → IsConj x y) ∧
      ∀ j ≤ k, (C.arrow i).f (W x y j) = W a h j ∧
        (C.stage i).Y.energy x (W x y j) ≤ (Bounds.U u:ℝ) := by
  have := (C.stage (i+1)).geom.proper
  have := (C.stage (i+1)).geom.discrete
  exact ConeAction.lift_at_scale u (C.arrow i).cone
    (fun v => (C.arrow i).cone.model_of_compatible v (C.compatible i v)) (C.arrow i).lengths
    (C.stage i).geom.segments (C.stage i).geom.hyperbolic
    (C.stage (i+1)).geom.segments (C.stage (i+1)).geom.hyperbolic a h k short

end FillingTower

namespace Bounds

theorem realized_bounds (p : ℕ) (hp : p.Prime) (big : P F < p) :
    ∃ s : MarkedSequence scales p (blocks F), s.Later ∧
      (∀ i a h t l, (s.Y i).Stable a t → IsConj a h →
        (∀ j < l, ¬ (s.Y i).elementary a (W a h j) ∧ (s.Y i).energy a (W a h j) ≤ scales.U) →
        (scales.s/100 ≤ t → l < scales.R) ∧ (0 < t → t < scales.s/100 → l < 3*scales.R)) ∧
      ∀ i a h, IsOfFinOrder a → IsConj a h → (s.Y i).energy a h ≤ scales.s →
        s.f i (W a h (n F-1)) = s.f i a := by
  obtain ⟨s,l⟩ := sequences p hp big
  refine ⟨s,l,?_,?_⟩
  · intro i a h t k st cn bd
    exact ⟨fun le => large_exit (s.est i) st le cn bd,
      fun pos lt => short_exit s.toSequence i st pos lt cn bd⟩
  intro i a h fin cn bd
  rw [← comparison.1]
  exact sharp_index s.toSequence i a h fin cn bd

end Bounds
end Engel
