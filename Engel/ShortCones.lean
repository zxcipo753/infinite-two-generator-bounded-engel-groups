module

public import Engel.ConeJunction

@[expose] public section

namespace Engel.Cone.Family
open Metric Real
variable {Y : Stage} {L R : ℝ} (P : Family Y L R)

def rimPoint (x : P.X) : P.upstairs.X := Point.base x

theorem shadow_distance (p : P.upstairs.X) (lo : ∀ i, R-0.001 ≤ P.level i p) :
    dist p (P.rimPoint (P.shadow p)) ≤ 0.001 := by
  rcases (P.shadow_exists p).choose_spec with ⟨e,_⟩|⟨i,k,t⟩
  · have eq : p = P.rimPoint (P.shadow p) := e
    rw [← eq,dist_self]; norm_num
  exact (t.radial P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)).le.trans
    (by linarith [lo i])

theorem short_base (x y : P.X) (e : dist (P.rimPoint x) (P.rimPoint y) ≤ 0.003) :
    dist x y ≤ 0.1 := by
  have hr := P.radius
  change glued (S := pieces P.δ P.F P.strong) (ρ := R) (.base x) (.base y) ≤ _ at e
  rw [glued_base hr (pieces_laws P.strong)] at e
  let d := dot (pieces P.δ P.F P.strong) R x y
  change d ≤ _ at e
  have h := dot_comparison hr (show d < 2*R by linarith)
  have w := mul_le_mul_of_nonneg_left
    (sinh_le_sinh.mpr (by linarith : d/2 ≤ 0.003/2)) pi_pos.le
  exact h.trans (w.trans (by linarith [mul_le_mul_of_nonneg_left (small_sinh 0.003 (by norm_num) (by norm_num)) pi_pos.le,pi_lt_four]))

theorem same_cone {p q : P.upstairs.X} {i : P.Index}
    (d : dist p q < R-P.level i p) :
    P.level i q < R ∧ P.arcCost i p q (P.level i p) (P.level i q) = dist p q := by
  have l : P.level i p < R := by linarith [dist_nonneg (x := p) (y := q)]
  have a := P.shadow_inside l
  rw [P.portal_eq l] at a
  have e := height_bound P.radius (pieces_laws P.strong) (pieces_nonempty P.strong) p q i
  change height (ρ := R) i q - height (ρ := R) i p ≤ dist p q at e
  rw [a.height_eq,ite_eq_left rfl] at e
  have k : P.level i q < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have b := P.shadow_inside k
  rw [P.portal_eq k] at b
  exact ⟨k,(local_cone P.radius (pieces_laws P.strong i) a b d).symm⟩

theorem near_pair (p q : P.upstairs.X) (d : dist p q ≤ 1/1000) :
    (dist (P.shadow p) (P.shadow q) ≤ 0.1 ∧ dist p (P.rimPoint (P.shadow p)) ≤ 1 ∧
      ∀ i, R-1 ≤ P.level i p ∧ R-1 ≤ P.level i q) ∨
    ∃ i, P.level i p < R ∧ P.level i q < R ∧ P.lamp i p (P.level i p) = p ∧
      P.level i p-P.fork i p q ≤ 1 ∧ P.level i q-P.fork i p q ≤ 1 := by
  by_cases flat : ∀ i, R-0.001 ≤ P.level i p ∧ R-0.001 ≤ P.level i q
  · have a := P.shadow_distance p (fun i => (flat i).1)
    have b := P.shadow_distance q (fun i => (flat i).2)
    refine Or.inl ⟨P.short_base _ _ ?_,by linarith,fun i => ⟨by linarith [(flat i).1],
      by linarith [(flat i).2]⟩⟩
    linarith [dist_triangle (P.rimPoint (P.shadow p)) p (P.rimPoint (P.shadow q)),
      dist_triangle p q (P.rimPoint (P.shadow q)),dist_comm p (P.rimPoint (P.shadow p))]
  right
  have bad : ∃ i, P.level i p < R-0.001 ∨ P.level i q < R-0.001 := by
    by_contra! k
    exact flat k
  obtain ⟨i,h⟩ := bad
  have pair : P.level i p < R ∧ P.level i q < R ∧
      P.arcCost i p q (P.level i p) (P.level i q) = dist p q := by
    rcases h with h|h
    · exact ⟨by linarith,P.same_cone (by linarith)⟩
    have e := P.same_cone (p := q) (q := p) (i := i) (by linarith [dist_comm p q])
    rw [P.arcCost_comm,dist_comm] at e
    exact ⟨e.1,by linarith,e.2⟩
  have k : |P.level i p-P.level i q| ≤ dist p q := by
    rw [← pair.2.2]
    exact radial_lower (P.level_nn _ _) (P.level_nn _ _) _
  refine ⟨i,pair.1,pair.2.1,P.lamp_inside pair.1,?_⟩
  rw [fork,pair.2.2]
  constructor <;> linarith [abs_le.mp k]

end Engel.Cone.Family
