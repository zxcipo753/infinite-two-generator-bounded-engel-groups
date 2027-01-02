module

public import Engel.ShortGeneratingPair

@[expose] public section

namespace Engel.Stage
open Bounds Subgroup
variable {Y : Stage} {u : ℕ} {σ : NC.Size} {E B : Subgroup Y.G}

theorem pair_structure (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (he : E ∈ Y.pairsAt u) :
    ∃ (d : ℝ) (K : Subgroup Y.G) (P : TwoPoles Y (NC.Cp σ) (10^8) (10^35) d (pairError u)),
      E = K ⊔ P.f.range ∧ Finite K ∧ P.f.range ≤ normalizer (K : Set Y.G) ∧
      (∀ N : Subgroup Y.G, Finite N → P.f.range ≤ normalizer (N : Set Y.G) → N ≤ K) ∧
      20*pairError u < d ∧ 2*(d-pairError u) ≤ Y.systole E ∧ Y.systole E ≤ 2*(d+pairError u) := by
  obtain ⟨a,b,x,y,l,r,h,_,rfl⟩ := he
  obtain ⟨e,_,lo,bounds⟩ := h.candidate geo ret cls
  rw [h.range_eq geo ret e] at lo bounds
  refine ⟨_,_,h.poles geo ret,?_,h.kernel_finite geo ret,h.normalizes geo ret cls,
    h.largest_finite geo ret cls,?_,bounds⟩
  · rw [h.pole_range geo ret]; rfl
  have t := (h.allowance geo).2.2
  have le : unitLength u ≤ L u := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  obtain ⟨i,j,_⟩ := pair_margins u
  unfold pairTest at i j
  linarith

/-- For nested candidates the ratio holds without any overlap or
alignment premise. The larger group's finite kernel lies in the
smaller group by maximality among finite normalized subgroups. -/
theorem strict_systole (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (he : E ∈ Y.pairsAt u) (hb : B ∈ Y.pairsAt u) (lt : E < B) :
    3/2*Y.systole B < Y.systole E := by
  obtain ⟨d,K,P,rfl,_,_,largest,_,low,_⟩ := pair_structure geo ret cls he
  obtain ⟨e,N,Q,rfl,fin,norm,_,gap,_,high⟩ := pair_structure geo ret cls hb
  have sub : N ≤ K ⊔ P.f.range :=
    (largest N fin ((show P.f.range ≤ K ⊔ P.f.range from le_sup_right).trans
      (lt.le.trans (sup_le le_normalizer norm)))).trans le_sup_left
  have gen (i) : P.generator i ∈ K ⊔ P.f.range :=
    (show P.f.range ≤ K ⊔ P.f.range from le_sup_right) ⟨_,rfl⟩
  obtain ⟨t,pos,st,cap⟩ := P.short_product
  by_contra! bad
  exact lt.not_ge (Q.short_generates norm sub (gen false) (gen true) (lt.le (gen false))
    (lt.le (gen true)) (P.generator_torsion false) (P.generator_torsion true)
    st pos (by linarith))

/-- Only comparability on a long overlap is left in Proposition 7.2. -/
def OverlapInclusion (Y : Stage) (u : ℕ) : Prop :=
  ∀ E ∈ Y.pairsAt u, ∀ B ∈ Y.pairsAt u,
    Y.LargeOverlap (10^8) (L u) (Y.orbitHull (10^8) E) (Y.orbitHull (10^8) B) →
    E ≤ B ∨ B ≤ E

theorem OverlapInclusion.comparison (h : Y.OverlapInclusion u)
    (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u) : Y.PairComparison u :=
  fun E he B hb overlap => ⟨h E he B hb overlap,strict_systole geo ret cls he hb⟩

theorem OverlapInclusion.geometry (h : Y.OverlapInclusion u)
    (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u) : Y.PairGeometry u :=
  (h.comparison geo ret cls).geometry geo ret cls

end Engel.Stage
