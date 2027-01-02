module

public import Engel.MetricQuotient
public import Engel.Retention

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {L D : ℝ}

/-- Divide all distances by L, retaining the points, the action and
the marked basepoint. -/
noncomputable def scaled (Y : Stage) {L : ℝ} (hl : 0 < L) : Stage where
  G := Y.G
  grp := Y.grp
  X := Y.X
  metric := {
    dist := fun x y : Y.X => dist x y / L
    dist_self := fun x => by simp
    dist_comm := fun x y => by rw [dist_comm]
    dist_triangle := fun x y z => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (dist_triangle _ _ _) hl.le
    eq_of_dist_eq_zero := fun {x y} e => dist_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right hl.ne') }
  act := Y.act
  iso := fun g x y => congrArg (· / L) (Y.iso g x y)
  base := Y.base

def toScaled (Y : Stage) {L : ℝ} (hl : 0 < L) : Y.X ≃ (Y.scaled hl).X := Equiv.refl _

theorem scaled_distance (hl : 0 < L) (x y : Y.X) :
    dist x y = L * dist (Y.toScaled hl x) (Y.toScaled hl y) :=
  (mul_div_cancel₀ (dist x y) hl.ne').symm

theorem scale_segments (hl : 0 < L) (seg : Y.Segments) : (Y.scaled hl).Segments := by
  intro x y s lo hi
  obtain ⟨a,rfl⟩ := (Y.toScaled hl).surjective x
  obtain ⟨b,rfl⟩ := (Y.toScaled hl).surjective y
  obtain ⟨z,_,e,k⟩ := seg a b (L*s) (mul_nonneg hl.le lo)
    ((mul_le_mul_of_nonneg_left hi hl.le).trans_eq (scaled_distance hl a b).symm)
  refine ⟨Y.toScaled hl z,Set.mem_univ _,mul_left_cancel₀ hl.ne' ?_,mul_left_cancel₀ hl.ne' ?_⟩
  · rw [← scaled_distance,e]
  rw [mul_sub,← scaled_distance,← scaled_distance,k]

theorem scale_hyperbolic (hl : 0 < L) (hyp : Hyperbolic Y.X D) :
    Hyperbolic (Y.scaled hl).X (D/L) := by
  have eq (x y z : Y.X) : gp x y z =
      L*gp (Y.toScaled hl x) (Y.toScaled hl y) (Y.toScaled hl z) := by
    rw [gp,gp,scaled_distance hl z x,scaled_distance hl z y,scaled_distance hl x y]
    ring
  intro x y z o
  obtain ⟨a,rfl⟩ := (Y.toScaled hl).surjective x
  obtain ⟨b,rfl⟩ := (Y.toScaled hl).surjective y
  obtain ⟨c,rfl⟩ := (Y.toScaled hl).surjective z
  obtain ⟨u,rfl⟩ := (Y.toScaled hl).surjective o
  apply le_of_mul_le_mul_left _ hl
  rw [mul_sub,mul_min_of_nonneg _ _ hl.le,mul_div_cancel₀ _ hl.ne',← eq,← eq,← eq]
  exact hyp a b c u

theorem scale_proper [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (hl : 0 < L) (cover : Y.CompactCover) :
    ProperSpace (Y.scaled hl).X ∧ ProperlyDiscontinuousSMul (Y.scaled hl).G (Y.scaled hl).X ∧
      (Y.scaled hl).CompactCover := by
  have fin (r : ℝ) : {a : (Y.scaled hl).G | (Y.scaled hl).disp a ((Y.scaled hl).base) ≤ r}.Finite := by
    apply (finite_movers Y.base (r*L)).subset
    intro a ha
    exact (div_le_iff₀ hl).mp ha
  have c : (Y.scaled hl).CompactCover := by
    obtain ⟨K,hK,k⟩ := cover
    have cont : Continuous (Y.toScaled hl) := by
      apply Metric.continuous_iff.mpr
      intro x ε he
      exact ⟨ε*L,mul_pos he hl,fun y hy => (div_lt_iff₀ hl).mpr hy⟩
    refine ⟨_,hK.image cont,?_⟩
    intro x
    obtain ⟨a,rfl⟩ := (Y.toScaled hl).surjective x
    obtain ⟨g,hg⟩ := k a
    exact ⟨g,_,hg,rfl⟩
  exact ⟨proper_space_of_moves _ fin c,proper_action_of_moves _ fin,c⟩

theorem scale_stable (hl : 0 < L) (a : Y.G) (t : ℝ) (ha : Y.Stable a t) :
    (Y.scaled hl).Stable a (t/L) := by
  intro x
  obtain ⟨y,rfl⟩ := (Y.toScaled hl).surjective x
  change Filter.Tendsto (fun n : ℕ => Y.disp (a^n) y / L / n) _ _
  simpa only [div_right_comm _ L] using (ha y).div_const L

end Engel.Stage
