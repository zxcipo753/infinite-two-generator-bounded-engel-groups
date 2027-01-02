module

public import Engel.NewElements
public import Engel.InfiniteOrder
public import Engel.Examples
public import Engel.ElementaryClass

@[expose] public section

namespace Engel
open Subgroup

/-- A nonempty filling needs only one specified model to produce a new
class. An unchanged stage is represented by a bijective transition. -/
def ChartTransition (Y Z : Stage) (f : Y.G →* Z.G) (p : ℕ) : Prop :=
  Function.Bijective f ∨
    ∃ (s U D : ℝ) (C : Exterior Y Z f s U) (P : C.Apices) (v : P.nodes),
      0 < s ∧ Hyperbolic Z.X D ∧ D ≤ s ∧ C.Centers ∧ P.HasModel v p

namespace ChartTransition
variable {Y Z : Stage} {f : Y.G →* Z.G} {p : ℕ} (h : ChartTransition Y Z f p)
include h

theorem reflect (seg : Z.Segments) (a b : Y.G)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (e : IsConj (f a) (f b)) : IsConj a b := by
  rcases h with bij|⟨s,U,D,C,P,_,hs,hyp,hd,centers,_⟩
  · obtain ⟨t,ht⟩ := isConj_iff.mp e
    obtain ⟨x,rfl⟩ := bij.2 t
    exact isConj_iff.mpr ⟨x,bij.1 (by rw [map_mul,map_mul,map_inv,ht])⟩
  exact P.reflect_conjugacy hs seg hyp hd centers ha hb e

theorem fresh (seg : Z.Segments) (hp : 0 < p) (a : Y.G)
    (ha : a^p ≠ 1) (hb : (f a)^p = 1) :
    ∃ b : Z.G, b^p = 1 ∧ ∀ x : Y.G, x^p = 1 → ¬ IsConj (f x) b := by
  rcases h with bij|⟨s,U,D,C,P,v,hs,hyp,hd,centers,model⟩
  · exact (ha (bij.1 (by rw [map_pow,hb,map_one]))).elim
  obtain ⟨b,_,pow,new⟩ := P.new_at hs seg hyp hd centers v model
  refine ⟨b,pow,fun x hx hc => ?_⟩
  have fin := (isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,hx⟩).finite_zpowers
  obtain ⟨u,hu⟩ := isConj_iff.mp hc
  apply new
  apply old_conj C.epi (S := (zpowers x).map f) ⟨_,fin,Set.Subset.rfl⟩ u⁻¹
  rintro _ rfl
  rw [← hu,inv_inv,mul_assoc u,inv_mul_cancel_left,inv_mul_cancel_right]
  exact mem_map_of_mem _ (mem_zpowers _)

end ChartTransition

namespace MarkedSequence
variable {d : Scales} {p b k : ℕ} (s : MarkedSequence d p b)

/-- All three fields of Later follow from proper cocompact actions and
local charts for the nonempty fillings after the first. -/
theorem later_of_charts (hp : 0 < p)
    [∀ i, ProperSpace (s.Y i).X]
    [∀ i, ProperlyDiscontinuousSMul (s.Y i).G (s.Y i).X]
    (cover : ∀ i, (s.Y i).CompactCover)
    (charts : ∀ i, 0 < i → ChartTransition (s.Y i) (s.Y (i+1)) (s.f i) p) : s.Later := by
  constructor
  · intro i
    have := s.infinite i
    obtain ⟨D,hd,_,hyp⟩ := (s.est i).metric_bound
    obtain ⟨a,ha⟩ := Stage.infinite_order (cover i) (s.est i).segments hyp hd
    exact ⟨a,fun e => ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,hp,e⟩)⟩
  · intro i a b ha hb e
    have fa : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,ha⟩
    have fb : IsOfFinOrder b := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp,hb⟩
    cases i with
    | zero => rw [s.start _ fa,s.start _ fb]
    | succ i => exact (charts _ (Nat.succ_pos i)).reflect (s.est _).segments a b fa fb e
  exact fun i hi => (charts i hi).fresh (s.est _).segments hp

theorem geometric_classes (hp : p.Prime) (hk : d.index ≤ k)
    [∀ i, ProperSpace (s.Y i).X]
    [∀ i, ProperlyDiscontinuousSMul (s.Y i).G (s.Y i).X]
    (cover : ∀ i, (s.Y i).CompactCover)
    (charts : ∀ i, 0 < i → ChartTransition (s.Y i) (s.Y (i+1)) (s.f i) p) :
    (OrderClasses (B k p) p).Infinite :=
  s.presented_classes (s.later_of_charts hp.pos cover charts) hp hk

end MarkedSequence

namespace Stage
variable {Y : Stage} {D : ℝ} {p : ℕ}

/-- The two algebraic and length fields of Estimates need no separate
assumptions once the history and action are available. -/
theorem geometric_estimates (d : Scales) (hist : History d.c p Y.G) (hp : Odd p)
    (hc : 0 < d.c) [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (hd : 0 < D) (size : 30000*D ≤ d.s)
    (proj : ∀ a b t, Y.Stable a t → d.s/100 ≤ t → IsConj a b →
      ∃ q g H N M, N + M + 12 ≤ d.R ∧ ∀ r : ℕ, 0 < r →
        (∀ j < r, ¬ Y.elementary a (W a b j) ∧ Y.energy a (W a b j) ≤ d.U) →
          AxisBounds r t q g H N M) : Estimates d Y where
  elementary _ _ vc := elementary_class hist hp hc _ vc
  segments := seg
  metric_bound := ⟨D,hd,size,hyp⟩
  lengths _ inf := positive_length cover seg hyp hd inf
  projections := proj

end Stage
end Engel
