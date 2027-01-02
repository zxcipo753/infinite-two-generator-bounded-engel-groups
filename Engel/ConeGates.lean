module

public import Engel.BaseSweep

@[expose] public section

namespace Engel.Cone.Family
open Metric Real
variable {Y : Stage} {L R : ℝ} (P : Family Y L R)

noncomputable def level (i : P.Index) (p : P.upstairs.X) := min R (height (ρ := R) i p)

theorem level_top (i : P.Index) (p : P.upstairs.X) : P.level i p ≤ R := min_le_left _ _

theorem level_eq {i : P.Index} {p : P.upstairs.X} {x : P.X} {s : ℝ}
    (c : Coord i x s (ρ := R) p) : P.level i p = s := by
  rw [level,c.height_eq,ite_eq_left rfl,min_eq_right (c.bounds P.radius).2.2]

theorem level_unique (i j : P.Index) (p : P.upstairs.X)
    (a : P.level i p < R) (b : P.level j p < R) : i = j := by
  have t : height (ρ := R) i p < R := (min_lt_iff.mp a).resolve_left (lt_irrefl _)
  have u : height (ρ := R) j p < R := (min_lt_iff.mp b).resolve_left (lt_irrefl _)
  have hr := P.radius
  cases p with
  | base => exact (lt_irrefl _ t).elim
  | apex w =>
    simp only [height] at t u
    split at t <;> split at u <;> grind
  | inner w x hx r l k =>
    simp only [height] at t u
    split at t <;> split at u <;> grind

theorem shadow_exists (p : P.upstairs.X) :
    ∃ x : P.X, (p = Point.base x ∧ ∀ i, P.level i p = R) ∨
      ∃ i : P.Index, P.level i p < R ∧ Coord i x (P.level i p) (ρ := R) p := by
  cases p with
  | base x => exact ⟨x,Or.inl ⟨rfl,fun i => min_self _⟩⟩
  | apex w =>
    obtain ⟨x,hx⟩ := pieces_nonempty P.strong w
    refine ⟨x,Or.inr ⟨w,?_⟩⟩
    rw [P.level_eq (Coord.tip hx)]
    exact ⟨by linarith [P.radius],.tip hx⟩
  | inner w x hx r hr lt =>
    refine ⟨x,Or.inr ⟨w,?_⟩⟩
    rw [P.level_eq (Coord.inside hx r hr lt)]
    exact ⟨lt,.inside hx r hr lt⟩

noncomputable def shadow (p : P.upstairs.X) := (P.shadow_exists p).choose

theorem shadow_inside {p : P.upstairs.X} {i : P.Index} (h : P.level i p < R) :
    Coord i (P.shadow p) (P.level i p) (ρ := R) p := by
  rcases (P.shadow_exists p).choose_spec with ⟨_,k⟩|⟨j,l,m⟩
  · exact (h.ne (k i)).elim
  obtain rfl := P.level_unique i j p h l
  exact m

theorem level_nn (i : P.Index) (p : P.upstairs.X) : 0 ≤ P.level i p := by
  rcases (P.level_top i p).eq_or_lt with e|e
  · linarith [P.radius]
  exact ((P.shadow_inside e).bounds P.radius).2.1

theorem gate_exists (i : P.Index) (x : P.X) :
    ∃ z ∈ i.val.carrier, (x ∈ i.val.carrier → x = z) ∧
      ∀ y ∈ i.val.carrier, gp x y z ≤ 10*P.δ := by
  have hd := P.positive
  by_cases a : x ∈ i.val.carrier
  · exact ⟨x,a,fun _ => rfl,fun y _ => by rw [gp,dist_self]; linarith⟩
  obtain ⟨z,hz,e⟩ := (infDist_lt_iff (pieces_nonempty P.strong i)).mp
    (lt_add_of_pos_right (infDist x i.val.carrier) hd)
  refine ⟨z,hz,fun l => (a l).elim,fun y hy => ?_⟩
  obtain ⟨w,hw,b⟩ := i.val.qc _ hz _ hy x P.δ hd
  have l := infDist_le_dist_of_mem (x := x) hw
  unfold gp at b ⊢
  linarith [dist_comm z x]

noncomputable def portal (i : P.Index) (p : P.upstairs.X) :=
  (P.gate_exists i (P.shadow p)).choose

theorem portal_mem (i : P.Index) (p : P.upstairs.X) : P.portal i p ∈ i.val.carrier :=
  (P.gate_exists i (P.shadow p)).choose_spec.1

theorem portal_eq {i : P.Index} {p : P.upstairs.X} (h : P.level i p < R) :
    P.shadow p = P.portal i p :=
  (P.gate_exists i (P.shadow p)).choose_spec.2.1 ((P.shadow_inside h).bounds P.radius).1

end Engel.Cone.Family
