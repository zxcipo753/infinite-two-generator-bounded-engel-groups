module

public import Engel.PairBridge

@[expose] public section

namespace Engel.Stage
open Subgroup Bounds

variable {Y : Stage} {u : ℕ} {a b : Y.G} {x y l r : Y.X} {σ : NC.Size}

theorem folded_test (h : Y.Bridge u a b x y l r) (geo : Geometry Y)
    (ret : Y.PairData u σ) (cls : σ.c = c u) (j : ℕ)
    (g : Y.G) (move : Y.Moves x (W a b (j+1) • x) (pairTest u) g) :
    g ∈ prefixTest (Y.testGroup l r (10^15)) a b (j+1) := by
  have := geo.proper
  have := geo.discrete
  have wd := elementary_width geo.cover geo.segments geo.hyperbolic (by norm_num)
    ret.history (NC.odd σ) ret.width
  have size := (pair_margins u).1
  have low := (h.margins geo.segments).1
  have unit := h.panel geo j
  have full := h.panel geo (j+1)
  have swing : Y.Swing (10^35) (dist x y) (W a b j • x) (W a b j • y) (W a b (j+1)) :=
    (h.turns geo).1.conj _
  have ord : IsOfFinOrder (W a b (j+1)) :=
    torsion_conj (Y := Y) h.left (isConj_iff.mpr ⟨W a b j,rfl⟩)
  refine endpoint geo.segments geo.hyperbolic (by norm_num) ret.history _ wd ret.displacement
    (by norm_num) (by positivity) (by linarith) a b (j+1) ord x (W a b j • x) l r
    ?_ ?_ (unit.junction geo.segments swing (by linarith)) ?_ g move
  · rw [cls]
    exact (h.margins geo.segments).2.trans_le unit.span
  · linarith [full.span]
  intro w hw z hz
  exact full.trisections geo.segments (by linarith) low _ ⟨w,hw,z,hz,rfl⟩

/-- Lemma 7.1. The endpoint representatives are those of the displayed
translate, including when its first endpoint changes at a vertex. -/
theorem Bridge.endpoint_test (h : Y.Bridge u a b x y l r) (geo : Geometry Y)
    (ret : Y.PairData u σ) (cls : σ.c = c u)
    (w : Y.G) (hw : w ∈ closure ({a,W a b (m u)} : Set Y.G))
    (g : Y.G) (move : Y.Moves (w • x) (w • W a b (m u-1) • x) (pairTest u) g) :
    g ∈ prefixTest (Y.testGroup l r (10^15)) a b (m u-1) := by
  have := h.finite geo ret
  have e : m u = (3*c u+10+1)+1 := by unfold m; omega
  rw [e] at hw move ⊢
  simp only [Nat.add_sub_cancel] at move ⊢
  exact translated_endpoint ret.history σ.two _ a b (3*c u+10+1)
    (by rw [cls]; omega) x (folded_test h geo ret cls _) w hw g move

/-- Existence and endpoint conclusion under the geometric action and
stage bounds alone. No estimates about the developed tree are inputs. -/
theorem pair_endpoint (geo : Geometry Y) (ret : Y.PairData u σ) (cls : σ.c = c u)
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (he : unitLength u ≤ Y.energy a b) :
    ∃ x y l r : Y.X, Y.Bridge u a b x y l r ∧ Finite (Y.testGroup l r (10^15)) ∧
      ∀ w ∈ closure ({a,W a b (m u)} : Set Y.G), ∀ g,
        Y.Moves (w • x) (w • W a b (m u-1) • x) (pairTest u) g →
        g ∈ prefixTest (Y.testGroup l r (10^15)) a b (m u-1) := by
  obtain ⟨x,y,l,r,h⟩ := choose_bridge geo ha hb he
  exact ⟨x,y,l,r,h,h.finite geo ret,h.endpoint_test geo ret cls⟩

end Engel.Stage
