module

public import Engel.TrackDomains

@[expose] public section

namespace Engel.Cayley
open FreeGroup

open Bounds Cone Metric Real
open scoped Pointwise
variable {Z : Stage} [MulAction Words Z.X] {u : ℕ} {i : Bool} {g : Words}

theorem first_family (u : ℕ) (rounding : sinh (10^35) ≤ (u:ℝ)) :
    ∃ C : Family tree (invEps u) (10^35), C.Small ∧
      (∀ j, ∃ W, initial j (blocks u) ∈ C.N W) ∧ ∀ W, C.E W = C.N W := by
  let hl := Layout.positive u
  let W := tree.scaled hl
  let : MulAction Words W.X := W.act
  let A : Frame W u := ⟨tree.toScaled hl,Stage.scaled_distance (Y := tree) hl,fun _ _ => rfl⟩
  exact A.family rounding (Stage.scale_segments hl tree_segments)
    (Stage.scale_hyperbolic hl tree_geometry.hyperbolic)

theorem initial_data : Nonempty InitialData := by
  obtain ⟨C,h,r,k⟩ := first_family F rounded_scale
  let q : Words →* tree.G := MonoidHom.id Words
  have lift (w : Words) (h : ∃ W, w ∈ C.N W) : ∃ W, q w ∈ C.N W := h
  refine ⟨⟨tree,tree_geometry,q,Function.surjective_id,
    ⟨1,of false,one_ne_of _⟩,fun j => (tree_short j).le,tree_free,tree_gap,C,h,?_,k⟩⟩
  intro j
  exact lift (initial j (blocks F)) (r j)

theorem start (up : SmallUpstairs) : Nonempty (Start F (blocks F)) := by
  obtain ⟨I⟩ := initial_data
  exact I.start up

end Engel.Cayley
