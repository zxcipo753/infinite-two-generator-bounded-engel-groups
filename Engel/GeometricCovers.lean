module

public import Engel.GeometricStages

@[expose] public section

namespace Engel
open Filter Subgroup
variable {M H : Type} [Group M] [Group H] {p k : ℕ}

def StageImage (M : Type) [Group M] : Prop :=
  ∃ Y : Stage, Geometry Y ∧ ¬ Group.IsVirtuallyCyclic Y.G ∧
    ∃ φ : M →* Y.G, Function.Surjective φ

theorem StageImage.free (s : StageImage M) :
    ∃ j : Words →* M, Function.Injective j := by
  obtain ⟨Y,h,n,q,o⟩ := s
  obtain ⟨j,inj⟩ := h.free n
  exact free_upstairs q o j inj

theorem StageImage.kernel (s : StageImage M) (q : M →* H) (law : Law k H) :
    ∃ (Y : Stage) (φ : M →* Y.G), Geometry Y ∧ Function.Surjective φ ∧
      ¬ Group.IsVirtuallyCyclic (q.ker.map φ) ∧
      ∃ j : Words →* Y.G, Function.Injective j ∧ j.range ≤ q.ker.map φ := by
  obtain ⟨Y,h,n,φ,o⟩ := s
  exact ⟨Y,φ,h,o,h.cover_kernel n q law φ o⟩

theorem no_finite_presentation (law : Law k H)
    (take : ∀ [Group.IsFinitelyPresented H], StageImage H) : ¬ Group.IsFinitelyPresented H := by
  intro h
  obtain ⟨j,inj⟩ := take.free
  exact no_free_subgroup law j inj

namespace Bounds
variable [Group.IsFinitelyPresented M]

theorem from_limit (p : LargePrime (P F)) (f : M →* (stages p).Limit)
    (onto : Function.Surjective f) : StageImage M := by
  obtain ⟨i,⟨φ,hφ⟩,hi⟩ := ((stage_cover (stages p) f onto).and (eventually_gt_atTop 0)).exists
  obtain ⟨geo,n⟩ := stages_geometry p i hi
  exact ⟨_,geo,n,φ,hφ⟩

theorem from_presented (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (f : M →* B k p) (onto : Function.Surjective f) : StageImage M := by
  let t : LargePrime (P F) := ⟨p,hp,big⟩
  obtain ⟨q,o,_⟩ := (stages t).presented_surjection (comparison.1.le.trans hk)
  exact from_limit t (q.comp f) (o.comp onto)

theorem from_residual (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (layer : ∃ j, LayerZero (B k p) j)
    (f : M →* residual (B k p)) (onto : Function.Surjective f) : StageImage M := by
  let t : LargePrime (P F) := ⟨p,hp,big⟩
  have := (residual_index_iff_layer hp.pos).mpr layer
  have := (stages t).perfect
  obtain ⟨q,o,_⟩ := (stages t).presented_surjection (comparison.1.le.trans hk)
  exact from_limit t ((q.comp (residual (B k p)).subtype).comp f)
    ((residual_onto hp (stages t).limit_power q o).comp onto)

theorem prime_above (x : ℕ) : ∃ p, x < p ∧ p.Prime := Nat.exists_infinite_primes (x+1)

theorem from_ordinary (hk : n F ≤ k) (f : M →* Diagonal k)
    (onto : Function.Surjective f) : StageImage M := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (diagonal_cover f onto)
  obtain ⟨p,le,hp⟩ := prime_above (max N (P F))
  obtain ⟨a,b⟩ := max_lt_iff.mp le
  obtain ⟨g,o⟩ := hN p a.le hp
  exact from_presented hp b hk g o

theorem from_perfect (f : M →* (primeMap stages).range) (onto : Function.Surjective f) :
    StageImage M := by
  have := large_infinite (P F)
  obtain ⟨p,e⟩ := (prime_covers stages f onto).exists
  obtain ⟨i,⟨φ,hφ⟩,hi⟩ := (e.and (eventually_gt_atTop 0)).exists
  obtain ⟨geo,n⟩ := stages_geometry p i hi
  exact ⟨_,geo,n,φ,hφ⟩

theorem from_relatively_free {I : Type} [Nontrivial I] (hk : n F ≤ k)
    (f : M →* RelFree I k) (onto : Function.Surjective f) : StageImage M := by
  obtain ⟨p,big,hp⟩ := prime_above (P F)
  obtain ⟨q,o⟩ := relatively_free_onto I k p
  exact from_presented hp big hk (q.comp f) (o.comp onto)

theorem infinite_relations (hp : p.Prime) (big : P F < p) (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (B k p) :=
  no_finite_presentation (law_B k p) (fun [_] =>
    from_presented hp big hk (MonoidHom.id _) Function.surjective_id)

theorem diagonal_relations (hk : n F ≤ k) : ¬ Group.IsFinitelyPresented (Diagonal k) :=
  no_finite_presentation (diagonal_law k) (fun [_] =>
    from_ordinary hk (MonoidHom.id _) Function.surjective_id)

theorem perfect_relations : ¬ Group.IsFinitelyPresented (primeMap stages).range :=
  no_finite_presentation (perfect_all_primes stages (k := scales.index) le_rfl).2.2.2.1
    (fun [_] => from_perfect (MonoidHom.id _) Function.surjective_id)

theorem limit_relations (t : LargePrime (P F)) : ¬ Group.IsFinitelyPresented (stages t).Limit :=
  no_finite_presentation ((stages t).limit_law le_rfl)
    (fun [_] => from_limit t (MonoidHom.id _) Function.surjective_id)

theorem free_relations (I : Type) [Nontrivial I] (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (RelFree I k) :=
  no_finite_presentation (relatively_free_law I k)
    (fun [_] => from_relatively_free (I := I) hk (MonoidHom.id _) Function.surjective_id)

end Bounds
end Engel
