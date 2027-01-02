module

public import Engel.ConeCompact

@[expose] public section

namespace Engel.ConeAction
open Cone
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)
    {X : Type} [MetricSpace X] [MulAction Y.G X] {D : ℝ} {F : Set (Set X)}
    (h : ∀ C ∈ F, Strong D C) (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (ι : Point (pieces D F h) ρ ≃ A.V)
    (metric : ∀ u v, dist (ι u) (ι v) = glued u v)
    (action : ∀ g u, ι (rotate h inv g u) = g • ι u)
    (φ : Y.X → X) (onto : Function.Surjective φ)
    (base : ∀ x, A.base x = ι (.base (φ x)))

include metric action onto base in
theorem compact_cover (hr : 1 ≤ ρ) (hl : 0 < L) (cover : Y.CompactCover)
    (d : Domains h inv f.ker) : Z.CompactCover := by
  obtain ⟨K,hK,cov⟩ := cover
  let Q := fun p => A.project (ι p)
  let T := fun W : pieces D F h =>
    {v : Z.X | ∃ p, Q p = v ∧ ∃ u ∈ d.K W, ∃ r, Coord W u.x r p}
  have comp : IsCompact (⋃ W ∈ d.reps, T W) :=
    d.finite.isCompact_biUnion (fun W hw => compact_sector hr Q (fun p q =>
      (quotient_short A.quotient _ _).trans_eq (metric p q)) (d.compact W hw))
  have cont : Continuous (fun x => A.project (A.base x)) := by
    apply Metric.continuous_iff.mpr
    intro y ε he
    refine ⟨L*ε,mul_pos hl he,fun x hx => ?_⟩
    exact lt_of_le_of_lt (quotient_short A.quotient _ _)
      (lt_of_mul_lt_mul_left ((A.short x y).trans_lt hx) hl.le)
  refine ⟨_,(hK.image cont).union comp,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := A.quotient.onto v
  obtain ⟨p,rfl⟩ := ι.surjective w
  have sector {W : pieces D F h} {x : X} {p : Point (pieces D F h) ρ} {r : ℝ}
      (i : Coord W x r p) : ∃ g : Z.G, g • Q p ∈ ⋃ U ∈ d.reps, T U := by
    obtain ⟨g,hg⟩ := d.covers W
    have j := i.rotate h inv g
    obtain ⟨k,_,fix,y,hy,e⟩ := d.reduce _ hg _ (j.bounds hr).1
    have a := j.rotate h inv k
    rw [fix,e] at a
    refine ⟨f k * f g,Set.mem_biUnion hg ⟨_,?_,y,hy,r,a⟩⟩
    unfold Q
    rw [action,action,A.equiv,A.equiv,mul_smul]
  cases p with
  | base x =>
    obtain ⟨z,rfl⟩ := onto x
    obtain ⟨g,hg⟩ := cov z
    exact ⟨f g,Or.inl ⟨_,hg,by dsimp only; rw [A.action,A.equiv,base]⟩⟩
  | apex W =>
    obtain ⟨x,hx⟩ := pieces_nonempty h W
    obtain ⟨g,hg⟩ := sector (W := W) (.tip hx)
    exact ⟨g,Or.inr hg⟩
  | inner W x hx r lo hi =>
    obtain ⟨g,hg⟩ := sector (W := W) (.inside hx r lo hi)
    exact ⟨g,Or.inr hg⟩

include metric action onto base in
theorem proper_cone [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (hr : 1 ≤ ρ) (hl : 0 < L) (cover : Y.CompactCover)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (d : Domains h inv f.ker) :
    ProperSpace Z.X ∧ ProperlyDiscontinuousSMul Z.G Z.X ∧ Z.CompactCover := by
  have iso (g : Y.G) (x y : X) : dist (g • x) (g • y) = dist x y := by
    obtain ⟨a,rfl⟩ := onto x
    obtain ⟨b,rfl⟩ := onto y
    apply mul_left_cancel₀ hl.ne'
    rw [← equiv,← equiv,← scale,← scale,Y.iso]
  obtain ⟨B,hb,shift⟩ := d.uniform iso
  have fin := A.finite_base_moves hr hl iso φ scale equiv h
    (fun x y => by rw [base,base,metric]; rfl) hb shift Y.base
  have cov := A.compact_cover h inv ι metric action φ onto base hr hl cover d
  exact ⟨Stage.proper_space_of_moves _ fin cov,Stage.proper_action_of_moves _ fin,cov⟩

end Engel.ConeAction
