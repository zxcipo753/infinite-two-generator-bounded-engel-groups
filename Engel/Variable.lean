module

public import Engel.Elementary
public import Engel.Middle

@[expose] public section

namespace Engel.Stage
open Subgroup

def DisplacementBound (Y : Stage) (b A : ℝ) : Prop :=
  ∀ S : Set Y.G, ¬ Group.IsVirtuallyCyclic (closure S) →
    ∀ x y : Y.X, (∀ g ∈ S, Y.Moves x y b g) → dist x y ≤ A

variable {Y : Stage} {D d A b : ℝ} {c p : ℕ}

/-- Proposition 5.4, with the elementary-subgroup facts made explicit.
The initial scale may be any b at least 100D. -/
theorem variable_displacement (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (hd : 0 < D) (hist : History c p Y.G) (e : ElementaryData Y.G)
    (hb : 100*D ≤ b) (ha : 0 ≤ A) (initial : Y.DisplacementBound b A)
    (dd : 0 ≤ d) : Y.DisplacementBound d (A + 100*((c:ℝ)+12)*(d+b)) := by
  intro S hS x y hs
  by_contra! long
  let L := ((c+1:ℕ):ℝ)*d + 4*d + 20*D
  have hl : 0 ≤ L := by unfold L; positivity
  have gap : 2*L + A < dist x y := by
    unfold L
    rw [Nat.cast_succ]
    have h₀ : 0 ≤ b := by linarith
    have hc : (0:ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith [mul_nonneg hc h₀,mul_nonneg hc dd]
  obtain ⟨z,_,hz,hz'⟩ := seg x y L hl (by linarith)
  obtain ⟨w,_,hw,hw'⟩ := seg x y (dist x y-L) (by linarith) (by linarith)
  have far : A < dist z w := by linarith [dist_triangle x z w]
  have mz : Middle D d (c+1) x y z := by
    unfold Middle gp
    rw [dist_comm z x,dist_comm y z]
    change _ ∧ L ≤ _ ∧ L ≤ _
    constructor
    · linarith
    constructor <;> linarith
  have mw : Middle D d (c+1) x y w := by
    unfold Middle gp
    rw [dist_comm w x,dist_comm y w]
    change _ ∧ L ≤ _ ∧ L ≤ _
    constructor
    · linarith
    constructor <;> linarith
  have large : ∃ g ∈ S, ¬ Y.Moves z w b g := by
    by_contra! h
    exact far.not_ge (initial S hS _ _ h)
  obtain ⟨g,hg,m⟩ := large
  have inf : ¬ IsOfFinOrder g := by
    by_cases h : Y.disp g z ≤ b
    · have h' : b < Y.disp g w := lt_of_not_ge (fun t => m ⟨h,t⟩)
      exact long_move hyp hd dd (hs _ hg) mw (hb.trans_lt h')
    exact long_move hyp hd dd (hs _ hg) mz (hb.trans_lt (lt_of_not_ge h))
  have sub : closure S ≤ e.E g := by
    apply (closure_le _).mpr
    intro h hh
    let u := difference g h
    have vc : Group.IsVirtuallyCyclic (spanMarks (window u g c)) := by
      by_contra hn
      apply far.not_ge
      apply initial _ hn
      rintro _ ⟨i,rfl⟩
      exact ⟨(test_moves hyp hd dd (hs _ hg) (hs _ hh) (min_le_right i (c+1)) mz).trans
        (by linarith),
        (test_moves hyp hd dd (hs _ hg) (hs _ hh) (min_le_right i (c+1)) mw).trans
        (by linarith)⟩
    have hu : u ∈ e.E g := elementary_window e hist inf vc
    have hm := (e.E g).mul_mem (e.contains g inf) hu
    apply e.rigidity g inf
    rwa [show g*u = h⁻¹*g*h by unfold u difference; group] at hm
  have := e.cyclic g inf
  exact hS (Group.IsVirtuallyCyclic.of_injective _ (inclusion_injective sub))

end Engel.Stage
