module

public import Engel.AxialCosets
public import Engel.GeometricFillings

@[expose] public section

namespace Engel.Cone.Family
open Subgroup NC Stage Bounds
variable {r : Size} {u : ℕ} (T : PositiveStage u (blocks u) r) (C : Family T.Y (invEps u) (10^35))

/-- Identification of the selected subgroup and the particular kernel
used on a piece. Neither a length floor on cosets nor a presentation
downstairs is part of the identification. -/
def Chosen (U : C.Index) : Prop :=
  (∃ e : AxisEmbedding r (C.E U), C.N U = AxialModel.N e) ∨
  ∃ (a b : T.Y.G) (x y l s : T.Y.X) (h : T.Y.Bridge u a b x y l s)
    (e : T.Y.PairEmbedding r (T.Y.edgeKernel u a b l s)
      (h.poles T.geom (pair_data T.retained)).f a (W a b (m u-1))),
    e.i.range = C.E U ∧ C.N U = (pairMap r e.α).ker.map e.i

theorem chosen_estimates (rounding : Real.sinh (10^35) ≤ (u:ℝ)) (cls : r.c = c u) (hp : P u < r.p) (choices : ∀ U, Chosen T C U) :
    (∀ U, C.Presentation U r) ∧ C.LongCosets := by
  constructor
  · intro U
    rcases choices U with ⟨e,k⟩|⟨a,b,x,y,l,s,h,e,im,k⟩
    · exact AxialModel.local_model e C U rfl k
    exact h.local_model T.geom (pair_data T.retained) e C U im k
  intro U g hg inf z hz fin ker
  rcases choices U with ⟨e,k⟩|⟨a,b,x,y,l,s,h,e,im,k⟩
  · rw [k] at ker
    exact AxialModel.long_coset e hp.le rounding T.length g hg inf z hz fin ker
  rw [k] at ker
  rw [← im] at hg hz
  exact h.long_coset T.geom (pair_data T.retained) e cls rounding g hg inf z hz fin ker

structure Carriers (d : Scales) : Prop where
  equivariant : C.Equivariant
  hyp : Hyperbolic C.upstairs.X (10^5)
  lifts : C.JointLifts (10^7)
  axes : C.Axes
  choices : ∀ U, Chosen T C U
  short : ∀ a, ¬ IsOfFinOrder a → ∀ t, T.Y.Stable a t → t ≤ 10^31 → ∃ U, a ∈ C.E U
  pairs : ∀ a b, IsOfFinOrder a → IsOfFinOrder b →
    d.ell ≤ T.Y.energy a b → T.Y.energy a b ≤ 3*d.ell →
    ∃ U, T.Y.pairSpan d.m a b ≤ C.E U

theorem Carriers.ordinary {d : Scales} (h : Carriers T C d) (rounding : Real.sinh (10^35) ≤ (u:ℝ)) (cls : r.c = c u) (hp : P u < r.p) :
    C.Ordinary d r := by
  obtain ⟨models,cosets⟩ := chosen_estimates T C rounding cls hp h.choices
  exact ⟨h.axes,models,cosets,h.short,h.pairs⟩

end Engel.Cone.Family

namespace Engel.Bounds
open Cone

def CarrierSystems : Prop :=
  ∀ r : NC.Size, r.c = c F → P F < r.p →
    ∀ T : PositiveStage F (blocks F) r, T.Y.Active scales →
      ∃ C : Family T.Y (invEps F) (10^35), Family.Carriers T C scales

theorem active_carriers (systems : CarrierSystems) : ActiveFillings := by
  apply active_geometric
  intro r cls hp T active
  obtain ⟨C,h⟩ := systems r cls hp T active
  exact ⟨C,h.equivariant,h.hyp,h.lifts,h.ordinary T C rounded_scale cls hp⟩

end Engel.Bounds
