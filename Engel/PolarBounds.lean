module

public import Engel.FinitePassage
public import Engel.ConstructQuotient

@[expose] public section

namespace Engel.Cone
open Real

theorem inner_lower {ρ r u b : ℝ} (hr : 1 ≤ ρ) (hu : 0 ≤ u) (hb : b/2 < r) (hp : 0 < r)
    (short : sinh r * sin (angle ρ u / 2) ≤ sinh (b/2)) :
    sinh r * u ≤ π * sinh ρ * sinh (b/2) := by
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have ht := sinh_pos_iff.mpr hp
  unfold angle at short
  have cut : u / sinh ρ ≤ π := by
    by_contra! ne
    rw [min_eq_left ne.le,sin_pi_div_two,mul_one] at short
    exact (sinh_lt_sinh.mpr hb).not_ge short
  rw [min_eq_right cut] at short
  have j := (mul_le_sin (show 0 ≤ u / sinh ρ / 2 by positivity) (by linarith))
  have h := (mul_le_mul_of_nonneg_left j ht.le).trans short
  apply le_trans _ (mul_le_mul_of_nonneg_left h (mul_pos pi_pos hs).le)
  exact le_of_eq (by have := pi_pos; field_simp)

theorem inner_upper {ρ r u : ℝ} (hr : 1 ≤ ρ) (hp : 0 ≤ r) (hu : 0 ≤ u) :
    2*sinh ρ*(sinh r * sin (angle ρ u / 2)) ≤ sinh r * u := by
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have ht := sinh_nonneg_iff.mpr hp
  have h := (sin_le (div_nonneg (angle_nonneg hr hu) (by norm_num : (0:ℝ) ≤ 2))).trans
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ht) (by positivity :
    0 ≤ 2*sinh ρ)).trans
  exact le_of_eq (by field_simp)

theorem inner_estimates {X : Type} [MetricSpace X] {D ρ r : ℝ} {S : Set (Piece X D)}
    {p q : Point S ρ} {W : S} {x y : X} (hr : 1 ≤ ρ) (small : 8*D ≤ 1)
    (laws : LengthLaws W.val) (i : Coord W x r p) (j : Coord W y r q) (hp : 0 < r) :
    (∀ b, b/2 < r → b < ρ-r → glued p q ≤ b →
      sinh r * dist x y ≤ π*sinh ρ*sinh (b/2)) ∧
    2*sinh ρ*sinh (glued p q/2) ≤ sinh r * (dist x y + 1) := by
  have lo := W.val.lower _ (i.bounds hr).1 _ (j.bounds hr).1
  have hi := W.val.upper _ (i.bounds hr).1 _ (j.bounds hr).1
  have ht := sinh_pos_iff.mpr hp
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  constructor
  · intro b hb hρ h
    apply (mul_le_mul_of_nonneg_left lo ht.le).trans
    apply inner_lower hr (dist_nonneg.trans lo) hb hp
    rw [← cone_formula hr i j,← local_cone hr laws i j (h.trans_lt hρ)]
    exact sinh_le_sinh.mpr (by linarith)
  have e := (Walk.arc .start i j).upper hr
  rw [zero_add] at e
  apply (mul_le_mul_of_nonneg_left (sinh_le_sinh.mpr (div_le_div_of_nonneg_right e
    (by norm_num : (0:ℝ) ≤ 2))) (by positivity : 0 ≤ 2*sinh ρ)).trans
  rw [cone_formula hr i j]
  exact (inner_upper hr hp.le (dist_nonneg.trans lo)).trans
    (mul_le_mul_of_nonneg_left (by linarith) ht.le)

end Engel.Cone

namespace Engel.ConeAction
open Cone Real
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

/-- Displacement at a fixed positive radius, compared with that of
the radial projection in the original metric. -/
def Radii : Prop :=
  ∀ v : A.nodes, ∀ w : A.V, ∀ r : ℝ, dist (A.vertex v) w = r → 0 < r → r < ρ →
    ∃ x : Y.X, ∀ g ∈ A.groupAt v,
      (∀ b, b/2 < r → b < ρ-r → dist w (g • w) ≤ b →
        sinh r * (Y.disp g x/L) ≤ π*sinh ρ*sinh (b/2)) ∧
      2*sinh ρ*sinh (dist w (g • w)/2) ≤ sinh r * (Y.disp g x/L + 1)

theorem glued_radii {X : Type} [MetricSpace X] [MulAction Y.G X] {D : ℝ}
    (hr : 1 ≤ ρ) (hl : 0 < L) (small : 8*D ≤ 1)
    {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (φ : Y.X → X) (onto : Function.Surjective φ)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (ι : Point (pieces D F h) ρ ≃ A.V)
    (metric : ∀ u v, dist (ι u) (ι v) = glued u v)
    (action : ∀ g u, ι (rotate h inv g u) = g • ι u)
    (apex : A.apex = Set.range (fun W => ι (.apex W))) : A.Radii := by
  intro v w r e hp ht
  have mem := (A.vertex_spec v).1
  rw [apex] at mem
  obtain ⟨W,hw⟩ := mem
  obtain ⟨p,rfl⟩ := ι.surjective w
  rw [← hw,metric] at e
  obtain ⟨y,t,i,_⟩ := apex_ball hr (pieces_laws h) (pieces_nonempty h) (e.trans_lt ht)
  have eq := (i.from_apex hr (pieces_laws h) (pieces_nonempty h)).symm.trans e
  subst t
  obtain ⟨x,rfl⟩ := onto y
  refine ⟨x,fun g hg => ?_⟩
  change g • A.vertex v = A.vertex v at hg
  rw [← hw,← action] at hg
  have fixed : translate h inv g W = W := Point.apex.inj (ι.injective hg)
  have j := i.rotate h inv g
  rw [fixed] at j
  have d : Y.disp g x/L = dist (φ x) (g • φ x) := by
    rw [Stage.disp,scale,equiv,mul_div_cancel_left₀ _ hl.ne']
  rw [d,← action,metric]
  exact inner_estimates hr small (pieces_laws h W) i j hp

end Engel.ConeAction
