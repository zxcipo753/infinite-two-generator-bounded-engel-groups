module

public import Engel.ApexGap
public import Engel.ApexConsequences

@[expose] public section

/-! Two apices downstairs. Use a midpoint of a nearly shortest link
between distinct pieces in the base. If all apices project to one point,
two short segments towards it would have small mutual product upstairs
and large mutual product downstairs. -/
namespace Engel
namespace Cone

variable {X T : Type} [MetricSpace X] [MetricSpace T] {D ρ δ r : ℝ} {S : Set (Piece X D)}

theorem fork_contradiction (hyp : Hyperbolic T δ) (u v o w : T) (b : ℝ)
    (room : 4*δ < r) (pos : 0 < δ)
    (lower : b - δ ≤ dist o w)
    (hu : dist u w ≤ b - r) (hv : dist v w ≤ b - r)
    (du : dist u o ≤ r) (dv : dist v o ≤ r) (far : 2*r - δ ≤ dist u v) : False := by
  have h := hyp u v w o
  rw [gp,gp,gp,dist_comm o u,dist_comm o v] at h
  rcases le_total (gp u w o) (gp v w o) with c|c <;>
    unfold gp at c <;> rw [dist_comm o u,dist_comm o v] at c
  · rw [min_eq_left c] at h
    linarith
  rw [min_eq_right c] at h
  linarith

theorem two_images (hr : 1 ≤ ρ) (laws : ∀ Y : S, LengthLaws Y.val)
    (ne : ∀ Y : S, Y.val.carrier.Nonempty) (seg : Segments X)
    (two : Nontrivial S) (hyp : Hyperbolic T δ) (pos : 0 < δ)
    (room : 4*δ < r) (lt : r < ρ) (q : Point S ρ → T)
    (short : ∀ x y, dist (q x) (q y) ≤ glued x y)
    (iso : ∀ z : X, ∀ u v, glued u (.base z) ≤ r → glued v (.base z) ≤ r →
      dist (q u) (q v) = glued u v)
    (low : ∀ z : X, ∀ b : ℝ, (∀ W : S, b ≤ glued (ρ := ρ) (.base z) (.apex W)) →
      ∀ Y : S, b ≤ dist (q (.base z)) (q (.apex Y))) :
    ∃ Y Z : S, q (.apex Y) ≠ q (.apex Z) := by
  let H := {a : ℝ | ∃ Y Z : S, Z ≠ Y ∧ ∃ x ∈ Z.val.carrier, ∃ y ∈ Y.val.carrier, a = dist x y}
  have nonempty : H.Nonempty := by
    obtain ⟨Y,Z,h⟩ := exists_pair_ne S
    obtain ⟨x,hx⟩ := ne Z
    obtain ⟨y,hy⟩ := ne Y
    exact ⟨_,Y,Z,h.symm,x,hx,y,hy,rfl⟩
  have lb : ∀ a ∈ H, (0:ℝ) ≤ a := by
    rintro _ ⟨_,_,_,_,_,_,_,rfl⟩
    exact dist_nonneg
  let d := sInf H
  have hd : 0 ≤ d := le_csInf nonempty lb
  have gap (Y Z : S) (h : Z ≠ Y) : 2*ρ + d ≤ glued (ρ := ρ) (.apex Y) (.apex Z) :=
    apex_gap hr laws ne hd (fun U V huv x hx y hy =>
      csInf_le ⟨0,lb⟩ ⟨U,V,huv,x,hx,y,hy,rfl⟩) h
  obtain ⟨_,⟨Y,Z,h,x,hx,y,hy,rfl⟩,near⟩ := exists_lt_of_csInf_lt nonempty
    (show sInf H < d + δ from lt_add_of_pos_right _ pos)
  obtain ⟨z,_,zx,zy⟩ := seg x y (dist x y/2) (by positivity) (half_le_self dist_nonneg)
  rw [dist_comm x z] at zx
  have tilt : 0 < r := by linarith
  obtain ⟨u,du,hu⟩ := descend hr laws ne seg z (Y := Z) hx tilt lt
  obtain ⟨v,dv,hv⟩ := descend hr laws ne seg z (Y := Y) hy tilt lt
  let b := ρ + dist x y / 2
  have center (W : S) : b - δ ≤ glued (ρ := ρ) (.base z) (.apex W) := by
    unfold b
    by_cases e : W = Z
    · subst W
      linarith [gap Y Z h,glued_triangle hr laws ne (.apex Y) v (.apex Z),
        glued_triangle hr laws ne v (.base z) (.apex Z)]
    linarith [gap Z W e,glued_triangle hr laws ne (.apex Z) u (.apex W),
      glued_triangle hr laws ne u (.base z) (.apex W)]
  refine ⟨Y,Z,fun he => ?_⟩
  apply fork_contradiction hyp (q u) (q v) (q (.base z)) (q (.apex Y)) b room pos
    (low z _ center Y) _ _ ((short _ _).trans du) ((short _ _).trans dv)
  · rw [iso z u v du dv]
    linarith [gap Z Y h.symm,glued_triangle hr laws ne (.apex Z) u (.apex Y),
      glued_triangle hr laws ne u v (.apex Y),glued_symm hr laws v (.apex Y)]
  · rw [he,dist_comm]
    exact (short _ _).trans (hu.trans (by unfold b; linarith))
  rw [dist_comm]
  exact (short _ _).trans (hv.trans (by unfold b; linarith))

end Cone
end Engel
