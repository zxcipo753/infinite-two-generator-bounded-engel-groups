module

public import Engel.Covers
public import Engel.Examples
public import Engel.Abelian
public import Engel.Direct
public import Engel.FiniteEngel

@[expose] public section

namespace Engel
open Filter Subgroup

variable {k p b : ℕ} {d : Scales} {M : Type} [Group M]

theorem not_free_law (k : ℕ) : ¬ Law k Words := by
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let y : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have step : x⁻¹*y⁻¹*x*y = x := by ext i; fin_cases i <;> rfl
  have ne : x ≠ 1 := fun h => (by decide : (1 : Fin 3) ≠ 0) (DFunLike.congr_fun h 0)
  have eq : e x y k = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [e,ih,step]
  let f : Words →* Equiv.Perm (Fin 3) := FreeGroup.lift (fun i => if i then x else y)
  intro law
  have h := congrArg f (law (FreeGroup.of true) (FreeGroup.of false))
  rw [map_e,map_one] at h
  exact ne (eq.symm.trans (by simpa [f] using h))

theorem no_free_subgroup (h : Law k M) (v : Words →* M) (hv : Function.Injective v) : False :=
  not_free_law k (fun x y => hv (by rw [map_e,h,map_one]))

theorem no_presentation (h : Law k M) {G : ℕ → Type} [∀ i, Group (G i)]
    (covers : Group.IsFinitelyPresented M → ∀ᶠ i in atTop, ∃ f : M →* G i, Function.Surjective f)
    (free : ∀ i, ∃ v : Words →* G i, Function.Injective v) : ¬ Group.IsFinitelyPresented M := by
  intro hfp
  obtain ⟨i,q,hq⟩ := (covers hfp).exists
  obtain ⟨j,hj⟩ := free i
  exact no_free_subgroup (push_law q hq h) j hj

theorem residual_cover [Group.IsFinitelyPresented M] (s : MarkedSequence d p b)
    (hp : p.Prime) (hk : d.index ≤ k) (hw : WilsonFG k)
    (f : M →* residual (B k p)) (hf : Function.Surjective f) :
    ∀ᶠ i in atTop, ∃ u : M →* (s.Y i).G, Function.Surjective u := by
  have := residual_index hp power_B (law_B k p) hw
  have := s.perfect
  obtain ⟨q,hq,_⟩ := s.presented_surjection hk
  exact stage_cover s ((q.comp (residual (B k p)).subtype).comp f) ((residual_onto hp s.limit_power q hq).comp hf :
    Function.Surjective ((q.comp (residual (B k p)).subtype).comp f))

theorem family_cover [Group.IsFinitelyPresented M] {pr : ℕ → ℕ}
    (s : ∀ i, MarkedSequence d (pr i) b)
    (f : M →* Words ⧸ eventualKernel (fun i => QuotientGroup.mk' (s i).kernel))
    (hf : Function.Surjective f) :
    ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∃ u : M →* ((s i).Y j).G, Function.Surjective u := by
  have h := cover_eventually atTop (fun i => QuotientGroup.mk' (s i).kernel)
    (fun _ => QuotientGroup.mk'_surjective _) (QuotientGroup.mk' _)
    (QuotientGroup.mk'_surjective _) (fun _ eq => (QuotientGroup.eq_one_iff _).mp eq) f hf
  filter_upwards [h] with i hi
  obtain ⟨q,hq⟩ := hi
  exact stage_cover (s i) q hq

theorem ordinary_cover [Group.IsFinitelyPresented M] {P : ℕ}
    (build : ∀ p : ℕ, p.Prime → P < p → MarkedSequence d p b)
    (hk : d.index ≤ k) (f : M →* Diagonal k) (hf : Function.Surjective f) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∀ h : P < p, ∀ᶠ i in atTop,
      ∃ u : M →* ((build p hp h).Y i).G, Function.Surjective u := by
  filter_upwards [diagonal_cover f hf] with p h hp big
  obtain ⟨q,hq⟩ := h hp
  obtain ⟨v,hv,_⟩ := (build p hp big).presented_surjection hk
  exact stage_cover _ (v.comp q) (hv.comp hq)

theorem composite {m : ℕ} (s : MarkedSequence d p b) (later : s.Later)
    (hp : p.Prime) (hk : d.index ≤ k) (hd : p ∣ m) :
    (OrderClasses (B k m) m).Infinite := by
  have := s.perfect
  have pos : 0 < d.index := by unfold Scales.index; omega
  exact composite_classes (pos.trans_le hk) hd s.limit_power (s.limit_law hk)
    _ (QuotientGroup.mk'_surjective _) (s.limit_classes later hp)

theorem ordinary_example {P : ℕ} (hk : 0 < k)
    (hi : ∀ p : ℕ, p.Prime → P < p → Infinite (B k p)) :
    closure (Set.range (QuotientGroup.mk' (tailKernel k) ∘ FreeGroup.of)) = ⊤ ∧
    TorsionFree (Diagonal k) ∧ Law k (Diagonal k) ∧ ¬ LocallyNilpotent (Diagonal k) ∧
    ∃ e : Abelianization (Diagonal k) ≃* Zpair, ∀ w, e (marked k w) = sums w := by
  refine ⟨marked_generators _ (QuotientGroup.mk'_surjective _),diagonal_torsionFree _,
    diagonal_law _,?_,abelianization hk⟩
  intro h
  have : Group.FG (Diagonal k) := Group.fg_of_surjective (QuotientGroup.mk'_surjective _)
  have : Group.IsNilpotent (⊤ : Subgroup (Diagonal k)) := h ⊤ inferInstance
  exact diagonal_not_nilpotent hi (Group.nilpotent_of_mulEquiv Subgroup.topEquiv)

end Engel
