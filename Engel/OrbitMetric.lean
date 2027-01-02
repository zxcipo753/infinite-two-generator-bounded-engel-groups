module

public import Engel.Ball
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

/-! Metric on the actual orbit set. A positive pointwise gap for
nontrivial moves suffices. Stabilizers need not be trivial. -/
namespace Engel.Cone
namespace Orbit

variable {X J : Type} [Group J] [MulAction J X]

abbrev Space (J X : Type) [Group J] [MulAction J X] := Quotient (MulAction.orbitRel J X)

def proj (J : Type) [Group J] [MulAction J X] (x : X) : Space J X := Quotient.mk _ x

theorem eq (x y : X) : proj J x = proj J y ↔ ∃ j : J, j • y = x := Quotient.eq

theorem out (x : Space J X) : proj J x.out = x := Quotient.out_eq x

variable [MetricSpace X]

def DiscreteMoves (J X : Type) [Group J] [MetricSpace X] [MulAction J X] : Prop :=
  ∀ x : X, ∃ t : ℝ, 0 < t ∧ ∀ j : J, j • x ≠ x → t ≤ dist x (j • x)

noncomputable def distance (u v : Space J X) : ℝ :=
  sInf (Set.range fun j : J => dist u.out (j • v.out))

theorem lower_out (u v : Space J X) (b : ℝ) :
    b ≤ distance u v ↔ ∀ j : J, b ≤ dist u.out (j • v.out) := by
  unfold distance
  have bb : BddBelow (Set.range fun j : J => dist u.out (j • v.out)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact dist_nonneg
  exact ⟨fun h j => h.trans (csInf_le bb ⟨j,rfl⟩),fun h =>
    le_csInf (Set.range_nonempty _) (by rintro _ ⟨j,rfl⟩; exact h j)⟩

variable (iso : ∀ (j : J) (x y : X), dist (j • x) (j • y) = dist x y)
include iso

theorem lower (x y : X) (b : ℝ) :
    b ≤ distance (proj J x) (proj J y) ↔ ∀ j : J, b ≤ dist x (j • y) := by
  obtain ⟨g,hg⟩ := (eq (J := J) _ _).mp (out (proj J x))
  obtain ⟨h,hh⟩ := (eq (J := J) _ _).mp (out (proj J y))
  rw [lower_out,← hg,← hh]
  constructor
  · intro H j
    have e := H (g*j*h⁻¹)
    rwa [mul_smul,mul_smul,inv_smul_smul,iso] at e
  intro H j
  rw [← iso g⁻¹,inv_smul_smul,← mul_smul,← mul_smul]
  exact H _

theorem symm (u v : Space J X) : distance u v = distance v u := by
  suffices h : ∀ a b : Space J X, distance a b ≤ distance b a from le_antisymm (h u v) (h v u)
  intro a b
  apply (lower_out _ _ _).mpr
  intro j
  rw [dist_comm,← iso j⁻¹,inv_smul_smul]
  exact (lower_out _ _ _).mp le_rfl _

theorem triangle (u v w : Space J X) : distance u w ≤ distance u v + distance v w := by
  apply sub_le_iff_le_add.mp
  apply (lower_out _ _ _).mpr
  intro g
  rw [sub_le_iff_le_add,add_comm]
  apply sub_le_iff_le_add.mp
  apply (lower_out _ _ _).mpr
  intro h
  rw [sub_le_iff_le_add,add_comm]
  have a := (lower_out u w _).mp le_rfl (g*h)
  rw [mul_smul] at a
  exact a.trans ((dist_triangle _ (g • v.out) _).trans_eq (by rw [iso]))

theorem definite (gap : DiscreteMoves J X) (u v : Space J X) (h : distance u v = 0) :
    u = v := by
  obtain ⟨t,ht,m⟩ := gap v.out
  have approx (b : ℝ) (hb : 0 < b) : ∃ j : J, dist u.out (j • v.out) < b := by
    by_contra! e
    exact hb.not_ge (((lower_out _ _ _).mpr e).trans_eq h)
  obtain ⟨g,hg⟩ := approx (t/2) (by linarith)
  by_cases e : u.out = g • v.out
  · exact (out u).symm.trans (((eq _ _).mpr ⟨g,e.symm⟩).trans (out v))
  obtain ⟨j,hj⟩ := approx (dist u.out (g • v.out)) (dist_pos.mpr e)
  have ne : (g⁻¹*j) • v.out ≠ v.out := by
    rw [mul_smul,ne_eq,inv_smul_eq_iff]
    exact fun a => hj.ne (congrArg (dist u.out) a)
  have p := m _ ne
  rw [mul_smul,← iso g,smul_inv_smul] at p
  linarith [dist_triangle (g • v.out) u.out (j • v.out),dist_comm u.out (g • v.out)]

@[instance_reducible]
noncomputable def metric (iso : ∀ (j : J) (x y : X), dist (j • x) (j • y) = dist x y)
    (gap : DiscreteMoves J X) : MetricSpace (Space J X) where
  dist := distance
  dist_self u := le_antisymm (by
    have h := (lower_out u u _).mp le_rfl 1
    simpa using h) ((lower_out _ _ _).mpr fun _ => dist_nonneg)
  dist_comm := symm iso
  dist_triangle := triangle iso
  eq_of_dist_eq_zero := definite iso gap _ _

theorem quotient (gap : DiscreteMoves J X) :
    let := metric iso gap
    QuotientMetric J X (Space J X) (proj J) := by
  let := metric iso gap
  exact ⟨fun u => ⟨_,out u⟩,iso,fun j _ => (eq _ _).mpr ⟨j,rfl⟩,lower iso⟩

end Orbit
end Engel.Cone
