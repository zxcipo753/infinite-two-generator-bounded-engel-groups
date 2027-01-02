module

public import Engel.Radial

@[expose] public section

namespace Engel.Cone
open Real

variable {X : Type} [MetricSpace X] {D ρ a b r t d : ℝ} {S : Set (Piece X D)}
  {p q w : Point S ρ} {Y Z : S} {x y z : X}

theorem Coord.identify (i : Coord Y x r p) (j : Coord Z y t p) (h : r < ρ) :
    Y = Z ∧ r = t ∧ (x = y ∨ r = 0) := by
  cases i with
  | rim => exact False.elim (lt_irrefl _ h)
  | tip => cases j; exact ⟨rfl,rfl,Or.inr rfl⟩
  | inside => cases j; exact ⟨rfl,rfl,Or.inl rfl⟩

theorem arc_triangle (hr : 1 ≤ ρ) (laws : LengthLaws Y.val)
    (i : Coord Y x r p) (j : Coord Y y t q) (k : Coord Y z d w) :
    stepCost ρ Y x r z d ≤ stepCost ρ Y x r y t + stepCost ρ Y y t z d := by
  obtain ⟨hx,h₀,_⟩ := i.bounds hr
  obtain ⟨hy,h₁,_⟩ := j.bounds hr
  obtain ⟨hz,h₂,_⟩ := k.bounds hr
  have hu := dist_nonneg.trans (Y.val.lower _ hx _ hy)
  have hv := dist_nonneg.trans (Y.val.lower _ hy _ hz)
  have hw := dist_nonneg.trans (Y.val.lower _ hx _ hz)
  exact polar_triangle h₀ h₁ h₂ (min_le_left _ _) (min_le_left _ _)
    (angle_nonneg hr hw) (min_le_left _ _)
    (angle_triangle hr hu hv (laws.tri _ hx _ hy _ hz))

theorem change_direction (hr : 1 ≤ ρ) (i : Coord Y x r p) (h : y = z ∨ t = 0) :
    stepCost ρ Y x r y t = stepCost ρ Y x r z t := by
  rcases h with rfl|rfl
  · rfl
  simp only [stepCost,polar_zero (i.bounds hr).2.1]

/-- Below the cost of reaching the rim, every prefix stays in the
starting cone. Each prefix can be replaced by one step in that cone. -/
theorem Walk.short (hr : 1 ≤ ρ) (laws : LengthLaws Y.val) (i : Coord Y x r p)
    (h : Walk p q a) (ha : a < ρ-r) :
    ∃ y t, Coord Y y t q ∧ t < ρ ∧ stepCost ρ Y x r y t ≤ a := by
  induction h with
  | start =>
    refine ⟨x,r,i,by linarith,?_⟩
    rw [stepCost,laws.refl _ (i.bounds hr).1,angle,zero_div,min_eq_right pi_pos.le,
      polar_radial le_rfl,sub_self]
  | @flat u a _ v ih =>
    obtain ⟨_,_,j,e,_⟩ := ih (by linarith [dist_nonneg (x := u) (y := v)])
    cases j
    exact False.elim (lt_irrefl _ e)
  | @arc q w a _ Z y z t d j k ih =>
    have hn : 0 ≤ stepCost ρ Z y t z d :=
      polar_pos (j.bounds hr).2.1 (k.bounds hr).2.1 _
    obtain ⟨u,v,f,hv,hf⟩ := ih (by linarith)
    obtain ⟨rfl,rfl,e⟩ := f.identify j hv
    rw [change_direction hr i e] at hf
    have hd := (arc_triangle hr laws i j k).trans (add_le_add_left hf _)
    refine ⟨z,d,k,?_,hd⟩
    have lo : |r-d| ≤ stepCost ρ Y x r z d :=
      radial_lower (i.bounds hr).2.1 (k.bounds hr).2.1 _
    linarith [(abs_le.mp lo).1]

theorem local_cone (hr : 1 ≤ ρ) (laws : LengthLaws Y.val)
    (i : Coord Y x r p) (j : Coord Y y t q) (h : glued p q < ρ-r) :
    glued p q = stepCost ρ Y x r y t := by
  have w := Walk.arc .start i j
  have e : min (ρ-r) (stepCost ρ Y x r y t) ≤ glued p q := by
    apply le_csInf ⟨_,w⟩
    intro a ha
    by_cases lt : a < ρ-r
    · obtain ⟨z,d,k,hd,he⟩ := Walk.short hr laws i ha lt
      obtain ⟨_,rfl,eq⟩ := k.identify j hd
      rw [change_direction hr i eq] at he
      exact (min_le_right _ _).trans he
    exact (min_le_left _ _).trans (le_of_not_gt lt)
  exact le_antisymm (by simpa only [zero_add] using w.upper hr) ((min_le_iff.mp e).resolve_left h.not_ge)

theorem cone_formula (hr : 1 ≤ ρ) (i : Coord Y x r p) (j : Coord Y y r q) :
    sinh (stepCost ρ Y x r y r / 2) =
      sinh r * sin (angle ρ (Y.val.length x y) / 2) := by
  let θ := angle ρ (Y.val.length x y)
  let d := stepCost ρ Y x r y r
  have hp := (i.bounds hr).2.1
  have hm : θ ≤ π := min_le_left _ _
  have hn : 0 ≤ θ := angle_nonneg hr
    (dist_nonneg.trans (Y.val.lower _ (i.bounds hr).1 _ (j.bounds hr).1))
  have ha : cos θ = cos (θ/2)^2 - sin (θ/2)^2 := by
    rw [← cos_two_mul',mul_div_cancel₀ _ (two_ne_zero (α := ℝ))]
  have hd : cosh d = cosh r * cosh r - sinh r * sinh r * cos θ := polar_law hp hp θ
  rw [ha] at hd
  have hh := cosh_add (d/2) (d/2)
  rw [add_halves] at hh
  apply (sq_eq_sq₀ (sinh_nonneg_iff.mpr (div_nonneg (polar_pos hp hp _) (by norm_num : (0:ℝ) ≤ 2)))
    (mul_nonneg (sinh_nonneg_iff.mpr hp) (sin_nonneg_of_nonneg_of_le_pi
      (by linarith : 0 ≤ θ/2) (by linarith)))).mp
  change sinh (d/2)^2 = (sinh r * sin (θ/2))^2
  linear_combination (hd - hh - cosh_sq_sub_sinh_sq (d/2) +
    cosh_sq_sub_sinh_sq r - sinh r^2 * sin_sq_add_cos_sq (θ/2)) / 2

end Engel.Cone
