module

public import Engel.GeometricAssembly
public import Engel.FixedEnds

@[expose] public section

namespace Engel.Cone
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    {D ρ : ℝ} {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F)

theorem fixes_apex (W : pieces D F h) (g : G) :
    rotate (ρ := ρ) h inv g (.apex W) = .apex W ↔
      (g • ·) '' W.val.carrier = W.val.carrier := by
  rw [rotate,Point.apex.injEq]
  exact ⟨fun eq => congrArg (fun V : pieces D F h => V.val.carrier) eq,
    fun eq => piece_ext h eq⟩

end Engel.Cone

namespace Engel.ConeAction
open Cone
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)
    {X : Type} [MetricSpace X] [MulAction Y.G X] {D : ℝ} {F : Set (Set X)}
    (h : ∀ C ∈ F, Strong D C)
    (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (ι : Point (pieces D F h) ρ ≃ A.V)
    (action : ∀ g x, ι (rotate h inv g x) = g • ι x)

include action in
theorem groupAt_piece (v : A.nodes) (W : pieces D F h) (tip : A.vertex v = ι (.apex W))
    (g : Y.G) : g ∈ A.groupAt v ↔ (g • ·) '' W.val.carrier = W.val.carrier := by
  change g • A.vertex v = A.vertex v ↔ _
  rw [tip,← action,ι.injective.eq_iff,fixes_apex]

include action in
theorem downstairs_piece (v : A.nodes) (W : pieces D F h) (tip : A.vertex v = ι (.apex W))
    (g : Z.G) : g • v.val = v.val ↔
      ∃ a : Y.G, (a • ·) '' W.val.carrier = W.val.carrier ∧ f a = g := by
  change g ∈ MulAction.stabilizer Z.G v.val ↔ _
  rw [← A.stabilizer_image]
  exact exists_congr (fun a => and_congr_left' (A.groupAt_piece h inv ι action v W tip a))

end Engel.ConeAction
