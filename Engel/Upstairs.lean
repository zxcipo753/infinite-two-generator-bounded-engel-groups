module

public import Engel.TwoApices

@[expose] public section

namespace Engel.ConeAction
open Cone

variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ D δ : ℝ}
    (A : ConeAction Y Z f L ρ)
    {X : Type} [MetricSpace X] {S : Set (Piece X D)}

theorem two_nodes (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (seg : Segments X)
    (two : Nontrivial S) (hyp : Hyperbolic Z.X δ) (pos : 0 < δ) (room : 80*δ < ρ)
    (ι : Point S ρ → A.V) (glue : ∀ u v, dist (ι u) (ι v) = glued u v)
    (tips : A.apex = Set.range fun W => ι (.apex W)) :
    Nontrivial A.nodes := by
  have tip (W : S) : ι (.apex W) ∈ A.apex := by rw [tips]; exact ⟨W,rfl⟩
  have lower (z : X) (b : ℝ) (h : ∀ W : S, b ≤ glued (ρ := ρ) (.base z) (.apex W))
      (v : A.V) (hv : v ∈ A.apex) : b ≤ dist (ι (.base z)) v := by
    rw [tips] at hv
    obtain ⟨W,rfl⟩ := hv
    rw [glue]
    exact h W
  have localIso (z : X) (u v : Point S ρ) (hu : glued u (.base z) ≤ ρ/20)
      (hv : glued v (.base z) ≤ ρ/20) :
      dist (A.project (ι u)) (A.project (ι v)) = glued u v := by
    have far (w : A.V) (hw : w ∈ A.apex) : ρ ≤ dist (ι (.base z)) w := by
      apply lower z ρ _ _ hw
      intro W
      by_contra! h
      rw [glued_symm hr laws] at h
      obtain ⟨_,_,i,lt⟩ := apex_ball hr laws ne h
      cases i
      exact lt_irrefl _ lt
    have gap (j : f.ker) (hj : j ≠ 1) : 4*(ρ/20) ≤ dist (ι (.base z)) (j • ι (.base z)) :=
      (le_min (by linarith) (by linarith)).trans
        (A.kernel _ ρ (by linarith) far j.val j.property (fun e => hj (Subtype.ext e)))
    rw [local_isometry A.quotient gap (by rw [glue]; exact hu) (by rw [glue]; exact hv),glue]
  obtain ⟨U,V,apart⟩ := two_images hr laws ne seg two hyp pos
    (r := ρ/20) (by linarith) (by linarith) (A.project ∘ ι)
    (fun x y => (quotient_short A.quotient _ _).trans_eq (glue x y)) localIso
    (fun z b h W => (A.quotient.lower _ _ _).mpr fun k =>
      lower z b h _ (A.invariant k.val _ (tip W)))
  exact ⟨⟨⟨_,_,tip U,rfl⟩,⟨_,_,tip V,rfl⟩,fun e => apart (congrArg Subtype.val e)⟩⟩

theorem non_elementary_upstairs {r : NC.Size} (B : ConeAction Y Z f L (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    (hl : 1 ≤ L) (compatible : ∀ v, B.Compatible v r)
    (floor : B.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (baseSeg : Segments X) {F : Set (Set X)} (strong : ∀ C ∈ F, Strong D C)
    (two : Nontrivial F)
    (ι : Point (pieces D F strong) (10^35) → B.V)
    (glue : ∀ u v, dist (ι u) (ι v) = glued u v)
    (tips : B.apex = Set.range fun W => ι (.apex W)) :
    ¬ Group.IsVirtuallyCyclic Z.G := by
  have nt : Nontrivial (pieces D F strong) := by
    obtain ⟨U,V,ne⟩ := exists_pair_ne F
    let emb : F → pieces D F strong :=
      fun C => ⟨strongPiece C.val (strong _ C.property),C,rfl⟩
    exact ⟨⟨emb U,emb V,fun e => ne (Subtype.ext (congrArg
      (fun W : pieces D F strong => W.val.carrier) e))⟩⟩
  exact B.non_elementary hl compatible floor hist seg hyp seg' hyp'
    (B.two_nodes (by norm_num) (pieces_laws strong) (pieces_nonempty strong)
      baseSeg nt hyp' (by norm_num) (by norm_num) ι glue tips)

end Engel.ConeAction
