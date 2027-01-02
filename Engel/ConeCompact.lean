module

public import Engel.ProperOrbit
public import Engel.PolarBounds
public import Mathlib.Data.Fintype.Order

@[expose] public section

namespace Engel.Cone
open Real
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    {D ρ : ℝ} {F : Set (Set X)} {h : ∀ C ∈ F, Strong D C}

/-- Directions have the intrinsic path metric, even when the subset
topology of the carrier is coarser. -/
structure Direction (W : pieces D F h) where
  x : X
  mem : x ∈ W.val.carrier

noncomputable instance directionMetric (W : pieces D F h) : MetricSpace (Direction W) where
  dist u v := W.val.length u.x v.x
  dist_self u := (pieces_laws h W).refl _ u.mem
  dist_comm u v := (pieces_laws h W).symm _ u.mem _ v.mem
  dist_triangle u v w := (pieces_laws h W).tri _ u.mem _ v.mem _ w.mem
  eq_of_dist_eq_zero := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ e
    have eq := dist_eq_zero.mp (le_antisymm ((W.val.lower _ hx _ hy).trans_eq e) dist_nonneg)
    subst y
    rfl

variable (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F)

/-- Only representatives need compact sets. The allowed translations
on each representative fix that piece and are killed in the quotient. -/
structure Domains (h : ∀ C ∈ F, Strong D C)
    (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F) (N : Subgroup G) where
  reps : Set (pieces D F h)
  finite : reps.Finite
  covers : ∀ W, ∃ g : G, translate h inv g W ∈ reps
  K : ∀ W : pieces D F h, Set (Direction W)
  compact : ∀ W ∈ reps, IsCompact (K W)
  reduce : ∀ W ∈ reps, ∀ x ∈ W.val.carrier, ∃ k ∈ N, translate h inv k W = W ∧
    ∃ y ∈ K W, k • x = y.x

variable {inv} {N : Subgroup G}

theorem Domains.uniform [N.Normal] (d : Domains h inv N)
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) :
    ∃ B : ℝ, 3 ≤ B ∧ ∀ W : pieces D F h, ∀ x ∈ W.val.carrier, ∀ y ∈ W.val.carrier,
      ∃ k ∈ N, dist x (k • y) ≤ B/10 := by
  have bdd (W : pieces D F h) : ∃ r : ℝ, W ∈ d.reps →
      ∀ u ∈ d.K W, ∀ v ∈ d.K W, dist u v ≤ r := by
    by_cases hw : W ∈ d.reps
    · obtain ⟨r,e⟩ := Metric.isBounded_iff.mp (d.compact W hw).isBounded
      exact ⟨r,fun _ _ hu _ hv => e hu hv⟩
    exact ⟨0,fun h' => (hw h').elim⟩
  choose r hr using bdd
  obtain ⟨b,hb⟩ := (d.finite.image r).exists_le
  refine ⟨max 3 (10*b),le_max_left _ _,?_⟩
  intro W x hx y hy
  obtain ⟨g,hg⟩ := d.covers W
  obtain ⟨k,hk,_,u,hu,ex⟩ := d.reduce _ hg _ (in_translate h inv g hx)
  obtain ⟨l,hl,_,v,hv,ey⟩ := d.reduce _ hg _ (in_translate h inv g hy)
  have m := (translate h inv g W).val.lower _ u.mem _ v.mem
  have e := m.trans ((hr _ hg u hu v hv).trans (hb _ (Set.mem_image_of_mem r hg)))
  refine ⟨g⁻¹*(k⁻¹*l)*g,?_,?_⟩
  · simpa only [inv_inv] using
      (Subgroup.Normal.conj_mem (H := N) inferInstance _ (N.mul_mem (N.inv_mem hk) hl) g⁻¹)
  rw [← ex,← ey] at e
  rw [mul_smul,mul_smul,← iso g x,smul_inv_smul,← iso k (g • x),mul_smul,smul_inv_smul]
  linarith [le_max_right (3:ℝ) (10*b)]

variable {W : pieces D F h}

theorem point_at (ρ : ℝ) {x : X} (hx : x ∈ W.val.carrier)
    {r : ℝ} (lo : 0 ≤ r) (hi : r ≤ ρ) :
    ∃ p : Point (pieces D F h) ρ, Coord W x r p := by
  rcases lo.eq_or_lt with t|t
  · subst r
    exact ⟨_,.tip hx⟩
  rcases hi.eq_or_lt with e|e
  · subst r
    exact ⟨_,.rim hx⟩
  exact ⟨_,.inside hx r t e⟩

theorem arc_upper (hr : 1 ≤ ρ) {p q : Point (pieces D F h) ρ} {x y : X} {r : ℝ}
    (i : Coord W x r p) (j : Coord W y r q) : glued p q ≤ W.val.length x y := by
  obtain ⟨hx,hp,ht⟩ := i.bounds hr
  have hu := dist_nonneg.trans (W.val.lower _ hx _ (j.bounds hr).1)
  have hρ := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  have e := (Walk.arc .start i j).upper hr
  rw [zero_add] at e
  apply e.trans
  have k := (inner_upper hr hp hu).trans (mul_le_mul_of_nonneg_right (sinh_le_sinh.mpr ht) hu)
  rw [← cone_formula hr i j] at k
  have pos := polar_pos hp hp (angle ρ (W.val.length x y))
  change 0 ≤ stepCost ρ W x r y r at pos
  have t := self_le_sinh_iff.mpr (div_nonneg pos (by norm_num : (0:ℝ) ≤ 2))
  apply le_of_mul_le_mul_left _ hρ
  linarith [mul_le_mul_of_nonneg_left t hρ.le]

theorem radial_upper (hr : 1 ≤ ρ) {p q : Point (pieces D F h) ρ} {x : X} {r t : ℝ}
    (i : Coord W x r p) (j : Coord W x t q) : glued p q ≤ |r-t| := by
  have e := (Walk.arc .start i j).upper hr
  rw [zero_add,stepCost,(pieces_laws h W).refl _ (i.bounds hr).1,angle,zero_div,
    min_eq_right pi_pos.le] at e
  rcases le_total t r with a|a
  · rwa [abs_of_nonneg (sub_nonneg.mpr a),← polar_radial a]
  rw [abs_of_nonpos (sub_nonpos.mpr a),neg_sub,← polar_radial a,polar_symm]
  exact e

/-- All radii over a compact set of directions form a compact set
for the actual glued metric. -/
theorem compact_sector {V : Type} [MetricSpace V] (hr : 1 ≤ ρ)
    (ι : Point (pieces D F h) ρ → V) (metric : ∀ p q, dist (ι p) (ι q) ≤ glued p q)
    {K : Set (Direction W)} (hc : IsCompact K) :
    IsCompact {v : V | ∃ p, ι p = v ∧ ∃ u ∈ K, ∃ r, Coord W u.x r p} := by
  let T := Direction W × Set.Icc (0:ℝ) ρ
  have ex (z : T) := point_at ρ z.1.mem z.2.property.1 z.2.property.2
  choose P hP using ex
  have cont : Continuous (fun z : T => ι (P z)) := by
    apply Metric.continuous_iff.mpr
    intro z ε he
    refine ⟨ε/2,by linarith,?_⟩
    intro w hw
    let m : T := (z.1,w.2)
    have a : dist (ι (P w)) (ι (P m)) ≤ dist w.1 z.1 :=
      (metric _ _).trans (arc_upper hr (hP w) (hP m))
    have b : dist (ι (P m)) (ι (P z)) ≤ dist w.2 z.2 := by
      rw [Subtype.dist_eq,Real.dist_eq]
      exact (metric _ _).trans (radial_upper hr (hP m) (hP z))
    rw [Prod.dist_eq,max_lt_iff] at hw
    linarith [dist_triangle (ι (P w)) (ι (P m)) (ι (P z))]
  have hu : IsCompact (Set.univ : Set (Set.Icc (0:ℝ) ρ)) := isCompact_univ
  convert (hc.prod hu).image cont using 1
  ext v
  constructor
  · rintro ⟨p,rfl,u,ku,r,i⟩
    let z : T := (u,⟨r,(i.bounds hr).2⟩)
    exact ⟨z,⟨ku,Set.mem_univ _⟩,congrArg ι ((hP z).unique hr i)⟩
  rintro ⟨z,⟨hz,_⟩,rfl⟩
  exact ⟨_,rfl,z.1,hz,_,hP z⟩

end Engel.Cone
