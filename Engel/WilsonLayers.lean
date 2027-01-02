module

public import Engel.NilpotentDetection

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G] {n k p : ℕ}

def LayerZero (G : Type) [Group G] (n : ℕ) : Prop :=
  (⊤ : Subgroup G).lowerCentralSeries n = (⊤ : Subgroup G).lowerCentralSeries (n+1)

theorem LayerZero.stable (h : LayerZero G n) (m : ℕ) :
    (⊤ : Subgroup G).lowerCentralSeries (n+m) = (⊤ : Subgroup G).lowerCentralSeries n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,lowerCentralSeries_succ,ih,← lowerCentralSeries_succ]
    exact h.symm

theorem LayerZero.map {H : Type} [Group H] (h : LayerZero G n)
    {f : G →* H} (onto : Function.Surjective f) : LayerZero H n := by
  have e := congrArg (Subgroup.map f) (show _ = _ from h)
  rwa [map_lowerCentralSeries,map_lowerCentralSeries,Subgroup.map_top,
    MonoidHom.range_eq_top.mpr onto] at e

theorem residual_layer [Group.FG G] (law : Law k G) :
    LayerZero G n ↔ (⊤ : Subgroup G).lowerCentralSeries n = residual G := by
  have le (m) : residual G ≤ (⊤ : Subgroup G).lowerCentralSeries m :=
    fun x hx => (residual_lower law x).mp hx m
  constructor
  · intro h
    refine le_antisymm (fun x hx => (residual_lower law x).mpr ?_) (le _)
    intro m
    apply lowerCentralSeries_antitone _ (Nat.le_add_left m n)
    rwa [h.stable]
  intro e
  exact le_antisymm (e.le.trans (le _)) (lowerCentralSeries_antitone _ (Nat.le_succ _))

theorem LayerZero.nil [Group.FG G] [Group.ResiduallyFinite G]
    (h : LayerZero G n) (law : Law k G) : Group.IsNilpotent G := by
  refine nilpotent_iff_lowerCentralSeries.mpr ⟨n,?_⟩
  rw [(residual_layer law).mp h]
  exact eq_bot_iff.mpr fun x hx => mem_bot.mpr
    (Group.eq_one_of_forall_finiteIndexNormalSubgroup _ (fun N => hx N.toSubgroup
      inferInstance inferInstance))

theorem layer_of_residual_class [Group.FG G] (law : Law k G)
    (h : (⊤ : Subgroup (G ⧸ residual G)).lowerCentralSeries n = ⊥) : LayerZero G n := by
  apply (residual_layer law).mpr
  exact le_antisymm (fun _ hx => (QuotientGroup.eq_one_iff _).mp
    (class_map (QuotientGroup.mk' _) h hx)) (fun x hx => (residual_lower law x).mp hx n)

/-- No quantification over primes or finite images is needed in this
criterion. Only one homogeneous degree must vanish, for each rank. -/
theorem wilson_iff_layer (k : ℕ) :
    WilsonFG k ↔ ∀ (I : Type) [Finite I], ∃ n, LayerZero (RelFree I k) n := by
  constructor
  · intro w I fin
    let H := RelFree I k
    have : Group.FG H := Group.fg_of_surjective (PresentedGroup.mk_surjective (lawRelations I k))
    have := residual_quotient H
    obtain ⟨n,h⟩ := nilpotent_iff_lowerCentralSeries.mp
      (w _ (push_law _ (QuotientGroup.mk'_surjective (residual H)) (relatively_free_law I k)))
    exact ⟨n,layer_of_residual_class (relatively_free_law I k) h⟩
  intro test H gr fg rf law
  obtain ⟨I,fin,f,hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp fg
  obtain ⟨n,layer⟩ := test I
  obtain ⟨q,hq⟩ := universal_factor law f hf
  exact (layer.map hq).nil law

theorem residual_index_iff_layer (hp : 0 < p) :
    (residual (B k p)).FiniteIndex ↔ ∃ n, LayerZero (B k p) n := by
  let H := B k p
  let R := residual H
  constructor
  · intro hi
    have : Finite (H ⧸ R) := finiteIndex_iff_finite_quotient.mp hi
    obtain ⟨n,h⟩ := nilpotent_iff_lowerCentralSeries.mp
      (finite_nilpotent (push_law _ (QuotientGroup.mk'_surjective R) (law_B k p)))
    exact ⟨n,layer_of_residual_class (law_B k p) h⟩
  rintro ⟨n,h⟩
  apply finiteIndex_iff_finite_quotient.mpr
  have := residual_quotient H
  have onto := QuotientGroup.mk'_surjective R
  have := (h.map onto).nil (push_law _ onto (law_B k p))
  exact nil_finite _ hp inferInstance (push_power _ onto power_B)

theorem layer_test [Group.FG G] (n : ℕ) :
    ∃ S : Set G, S.Finite ∧ S ⊆ (⊤ : Subgroup G).lowerCentralSeries n ∧
      (LayerZero G n ↔ S ⊆ (⊤ : Subgroup G).lowerCentralSeries (n+1)) := by
  obtain ⟨S,fin,m,h⟩ := finite_central_tests (G := G) n
  exact ⟨S,fin,m,fun e => by rw [← show _ = _ from e]; exact m,
    fun s => le_antisymm (h _ inferInstance s) (lowerCentralSeries_antitone _ (Nat.le_succ _))⟩

end Engel
