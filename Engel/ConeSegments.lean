module

public import Engel.SectorCut
public import Engel.ProperCone

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {D ρ : ℝ} {F : Set (Set X)}
    {h : ∀ C ∈ F, Strong D C} {p q : Point (pieces D F h) ρ}

/-- Split a walk at a prescribed cost. Only the edge being split
needs a path approximation, so the error is independent of the walk. -/
theorem Walk.cut (hr : 1 ≤ ρ) (seg : Segments X) {a s ε : ℝ} (w : Walk p q a)
    (lo : 0 ≤ s) (hi : s ≤ a) (he : 0 < ε) :
    ∃ z, glued p z ≤ s ∧ glued z q ≤ a-s+ε := by
  have tri := glued_triangle hr (pieces_laws h) (pieces_nonempty h) (ρ := ρ)
  induction w with
  | start =>
    have z := Walk.upper hr (Walk.start (p := p))
    exact ⟨p,z.trans lo,by linarith⟩
  | @flat x b path y ih =>
    by_cases k : s ≤ b
    · obtain ⟨z,u,v⟩ := ih k
      refine ⟨z,u,(tri z (.base x) (.base y)).trans ?_⟩
      have m : glued (S := pieces D F h) (ρ := ρ) (.base x) (.base y) ≤ dist x y :=
        base_short hr h x y
      linarith
    obtain ⟨u,_,e,f⟩ := seg x y (s-b) (by linarith) (by linarith)
    refine ⟨.base u,(path.flat u).upper hr |>.trans (by linarith),?_⟩
    exact (base_short hr h u y).trans (by linarith)
  | @arc v z b path W x y r t i j ih =>
    by_cases k : s ≤ b
    · obtain ⟨u,m,n⟩ := ih k
      exact ⟨u,m,(tri u v z).trans (by linarith [(Walk.arc .start i j).upper hr])⟩
    obtain ⟨u,m,n⟩ := cut_arc hr i j (show 0 ≤ s-b by linarith) (by linarith) he
    exact ⟨u,(tri p v u).trans (by linarith [path.upper hr]),by linarith⟩

end Engel.Cone

namespace Engel.ConeAction
open Cone
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)
    {X : Type} [MetricSpace X] {D : ℝ} {F : Set (Set X)}
    {h : ∀ C ∈ F, Strong D C}

/-- The minimum distance to the second endpoint on a closed ball
is attained downstairs, even if no minimizing walk was supplied. -/
theorem segments [ProperSpace Z.X] (hr : 1 ≤ ρ) (seg : Segments X)
    (ι : Point (pieces D F h) ρ ≃ A.V) (metric : ∀ u v, dist (ι u) (ι v) = glued u v) :
    Z.Segments := by
  intro x y s lo hi
  obtain ⟨a,rfl⟩ := A.quotient.onto x
  obtain ⟨b,rfl⟩ := A.quotient.onto y
  obtain ⟨p,rfl⟩ := ι.surjective a
  let x := A.project (ι p)
  let y := A.project b
  obtain ⟨u,hu,minimal⟩ := (isCompact_closedBall x s).exists_isMinOn
    ⟨x,Metric.mem_closedBall_self lo⟩ (continuous_id.dist (continuous_const (y := y))).continuousOn
  have upper : dist u y ≤ dist x y - s := by
    by_contra! lt
    let ε := (dist u y - (dist x y - s))/4
    have he : 0 < ε := by unfold ε; linarith
    have cut : ¬ ∀ j : f.ker, dist x y + ε ≤ dist (ι p) (j • b) :=
      mt (A.quotient.lower _ _ _).mpr (not_le.mpr (lt_add_of_pos_right (dist x y) he))
    push Not at cut
    obtain ⟨j,hj⟩ := cut
    obtain ⟨q,hq⟩ := ι.surjective (j • b)
    rw [← hq,metric] at hj
    obtain ⟨c,w,hc⟩ := exists_lt_of_csInf_lt (connected hr (pieces_laws h) (pieces_nonempty h) p q)
      (show glued p q < dist x y + 2*ε by linarith)
    have eq : A.project (ι q) = y := by rw [hq,A.quotient.orbit]
    have short (v z) := (quotient_short A.quotient (ι v) (ι z)).trans_eq (metric v z)
    have le := short p q
    rw [eq] at le
    obtain ⟨z,l,r⟩ := Walk.cut hr seg w lo (hi.trans (le.trans (Walk.upper hr w))) he
    have mem : A.project (ι z) ∈ Metric.closedBall x s :=
      Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le ((short p z).trans l))
    have m : dist u y ≤ dist (A.project (ι z)) y := minimal mem
    have v := (short z q).trans r
    rw [eq] at v
    unfold ε at hc v
    linarith
  have h₁ : dist x u ≤ s := (dist_comm _ _).trans_le (Metric.mem_closedBall.mp hu)
  have h₂ := dist_triangle x u y
  exact ⟨u,Set.mem_univ _,show dist x u = s by linarith,show dist u y = dist x y-s by linarith⟩

end Engel.ConeAction
