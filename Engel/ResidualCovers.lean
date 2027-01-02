module

public import Engel.SandwichResidual

@[expose] public section

namespace Engel.Bounds
open Filter Subgroup
variable {k p b : ℕ} {M : Type} [Group M]

theorem residual_late [Group.IsFinitelyPresented M]
    (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (s : MarkedSequence scales p b)
    (f : M →* residual (B k p)) (onto : Function.Surjective f) :
    ∀ᶠ i in atTop, ∃ u : M →* (s.Y i).G, Function.Surjective u := by
  have := index_at k hp big
  have := s.perfect
  obtain ⟨q,h,_⟩ := s.presented_surjection (comparison.1.le.trans hk)
  exact stage_cover s ((q.comp (residual (B k p)).subtype).comp f)
    ((residual_onto hp s.limit_power q h).comp onto)

theorem residual_stage [Group.IsFinitelyPresented M]
    (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (f : M →* residual (B k p)) (onto : Function.Surjective f) :
    StageImage M ∧ KernelCopies f :=
  ⟨from_residual hp big hk (vanishing_layer k hp big) f onto,
    copies_residual hp big hk (index_at k hp big) f onto⟩

theorem residual_relations (hp : p.Prime) (big : P F < p) (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (residual (B k p)) := by
  intro h
  obtain ⟨j,inj⟩ := (residual_stage hp big hk (MonoidHom.id _) Function.surjective_id).1.free
  exact no_free_subgroup (law_B k p) ((residual (B k p)).subtype.comp j)
    ((residual (B k p)).subtype_injective.comp inj)

theorem series_cover [Group.IsFinitelyPresented M] (t : LargePrime (P F))
    (f : M →* (series t).Limit) (onto : Function.Surjective f) :
    StageImage M ∧ KernelCopies f := by
  obtain ⟨i,⟨q,hq⟩,hi⟩ := ((stage_cover (series t) f onto).and (eventually_gt_atTop 0)).exists
  obtain ⟨geo,n⟩ := (series_tail t).2.2 i hi
  exact ⟨⟨_,geo,n,q,hq⟩,copies_limit t f onto⟩

theorem series_perfect_cover [Group.IsFinitelyPresented M]
    (f : M →* (primeMap series).range) (onto : Function.Surjective f) :
    StageImage M ∧ KernelCopies f := by
  have := large_infinite (P F)
  obtain ⟨t,u⟩ := (prime_covers series f onto).exists
  obtain ⟨i,⟨q,hq⟩,hi⟩ := (u.and (eventually_gt_atTop 0)).exists
  obtain ⟨geo,n⟩ := (series_tail t).2.2 i hi
  exact ⟨⟨_,geo,n,q,hq⟩,copies_perfect f onto⟩

theorem series_relations (t : LargePrime (P F)) :
    ¬ Group.IsFinitelyPresented (series t).Limit ∧
    ¬ Group.IsFinitelyPresented (primeMap series).range :=
  ⟨no_finite_presentation ((series t).limit_law le_rfl) (fun [_] =>
    (series_cover t (MonoidHom.id _) Function.surjective_id).1),
    no_finite_presentation (perfect_all_primes series (k := scales.index) le_rfl).2.2.2.1
      (fun [_] => (series_perfect_cover (MonoidHom.id _) Function.surjective_id).1)⟩

end Engel.Bounds
