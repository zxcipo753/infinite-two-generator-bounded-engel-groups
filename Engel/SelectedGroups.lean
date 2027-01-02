module

public import Engel.BridgeFamily

@[expose] public section

namespace Engel.Stage
open Bounds Subgroup NC Cone
variable {Y : Stage} {u : ℕ} {σ : Size} {E : Subgroup Y.G}

/-- The remaining pair comparison is only about pairs coming from
bridges, with both the lower and upper energy cutoffs. -/
def PairComparison (Y : Stage) (u : ℕ) : Prop :=
  ∀ E ∈ Y.pairsAt u, ∀ B ∈ Y.pairsAt u,
    Y.LargeOverlap (10^8) (L u) (Y.orbitHull (10^8) E) (Y.orbitHull (10^8) B) →
    (E ≤ B ∨ B ≤ E) ∧ (E < B → 3/2*Y.systole B < Y.systole E)

def selected (Y : Stage) (u : ℕ) := MaxPairs (Y.pairsAt u) ∪ Y.Axials (10^31)

theorem pair_source (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (he : E ∈ Y.pairsAt u) :
    (∃ a b, Y.energy a b ≤ 3*unitLength u ∧ Y.finiteExtension (Y.pairSpan (m u) a b) E) ∧
    (Y.spectrum E).Nonempty ∧ (L u:ℝ) < Y.systole E := by
  obtain ⟨a,b,x,y,l,r,h,le,rfl⟩ := he
  obtain ⟨e,ext,lo,_⟩ := h.candidate geo ret cls
  rw [← h.range_eq geo ret e]
  refine ⟨⟨a,b,le,ext⟩,?_,lo⟩
  by_contra ne
  unfold systole at lo
  rw [Set.not_nonempty_iff_eq_empty.mp ne,Real.sInf_empty] at lo
  linarith [Nat.cast_nonneg (α := ℝ) (L u)]

theorem comparison_candidates (geo : Geometry Y) (ret : Y.PairData u σ)
    (cls : σ.c = c u) (cmp : Y.PairComparison u) :
    Y.Candidates (10^8) (L u) (Y.pairsAt u) (Y.orbitHull (10^8)) := by
  have := geo.proper
  have := geo.discrete
  exact hull_candidates geo.cover geo.segments geo.hyperbolic (by norm_num)
    (Nat.cast_pos.mpr (length_pos _)) pairs_invariant
    (fun _ h => (pair_source geo ret cls h).2.1)
    (fun _ h => (pair_source geo ret cls h).2.2) cmp

variable (cnd : Y.Candidates (10^8) (L u) (Y.pairsAt u) (Y.orbitHull (10^8)))
include cnd

theorem selected_invariant (he : E ∈ Y.selected u) (g : Y.G) :
    E.map (MulAut.conj g).toMonoidHom ∈ Y.selected u := by
  rcases he with h|h
  · exact Or.inl (cnd.maximal_invariant E h g)
  exact Or.inr (axial_invariant h g)

theorem selected_spectrum (he : E ∈ Y.selected u) : (Y.spectrum E).Nonempty := by
  rcases he with h|⟨g,t,pos,st,_,rfl⟩
  · exact cnd.translation E h.1
  exact ⟨t,pos,g,powerGroup_self _,st⟩

theorem selected_pairs (geo : Geometry Y) {a b : Y.G}
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b)
    (lo : unitLength u ≤ Y.energy a b) (hi : Y.energy a b ≤ 3*unitLength u) :
    ∃ E ∈ Y.selected u, Y.pairSpan (m u) a b ≤ E := by
  obtain ⟨x,y,l,r,h⟩ := choose_bridge geo ha hb lo
  obtain ⟨E,he,sub⟩ := cnd.maximal_above
    (show Y.pairGroup u a b l r ∈ Y.pairsAt u from ⟨a,b,x,y,l,r,h,hi,rfl⟩)
  exact ⟨E,Or.inl he,le_trans le_sup_right sub⟩

theorem selected_orbits (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u) :
    ∃ S : Set (Subgroup Y.G), S.Finite ∧ S ⊆ Y.selected u ∧
      ∀ E ∈ Y.selected u, ∃ g : Y.G, E.map (MulAut.conj g).toMonoidHom ∈ S := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨P,p,hp,a⟩ := cnd.finite_orbits geo.cover (m u) (3*unitLength u)
    (fun _ h => (pair_source geo ret cls h).1)
  obtain ⟨Q,q,hq,b⟩ := axial_orbits geo.cover geo.segments geo.hyperbolic (by norm_num) (10^31)
  refine ⟨P ∪ Q,p.union q,Set.union_subset_union hp hq,?_⟩
  rintro E (h|h)
  · obtain ⟨g,t⟩ := a E h
    exact ⟨g,Or.inl t⟩
  obtain ⟨g,t⟩ := b E h
  exact ⟨g,Or.inr t⟩

theorem selected_stabilizer (geo : Geometry Y)
    (tests : ∀ E ∈ MaxPairs (Y.pairsAt u), Y.DirectedTest E)
    (he : E ∈ Y.selected u) (g : Y.G) :
    (g • ·) '' Y.orbitHull (10^8) E = Y.orbitHull (10^8) E ↔ g ∈ E := by
  have := geo.proper
  have := geo.discrete
  rcases he with h|⟨z,t,pos,st,_,rfl⟩
  · exact maximal_stabilizer geo.cover geo.segments geo.hyperbolic (by norm_num) cnd h (tests E h) g
  have inf := stable_infinite st pos
  obtain ⟨γ,ax⟩ := axis_exists geo.cover geo.segments geo.hyperbolic (by norm_num) inf
  exact axial_stabilizer geo.cover geo.segments geo.hyperbolic (by norm_num) inf ax g

end Engel.Stage
