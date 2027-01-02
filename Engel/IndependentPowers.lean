module

public import Engel.FreeSteps
public import Engel.SharedEnds
public import Engel.ArbitraryProjections

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {D t : ℝ} {a b : Y.G} {γ β : ℝ → Y.X}

theorem orbit_products (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (ax : Y.AxisLine a γ) (bx : Y.AxisLine b β)
    (disjoint : ∀ e f : ℝ, |e| = 1 → |f| = 1 → ¬ Y.RayMatch γ β e f) :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ i j : ℤ, gp (a^i • γ 0) (b^j • γ 0) (γ 0) ≤ q := by
  obtain ⟨B,cap⟩ := disjoint_products disjoint
  obtain ⟨u,_,st⟩ := stable_exists (Y := Y) a
  obtain ⟨v,_,su⟩ := stable_exists (Y := Y) b
  refine ⟨max 0 B + 400*D + dist (γ 0) (β 0), by positivity, fun i j => ?_⟩
  have p := axis_translation hyp hd ax st i 0
  have r := axis_translation hyp hd bx su j 0
  have e := dist_triangle (b^j • γ 0) (b^j • β 0) (β (0+j*v))
  rw [Y.iso] at e
  have h := Cone.gp_change (b^j • γ 0) (a^i • γ 0) (γ (0+i*u)) (γ 0)
  rw [gp_comm, gp_comm (b^j • γ 0)] at h
  linarith [Cone.gp_change (γ (0+i*u)) (b^j • γ 0) (β (0+j*v)) (γ 0),
    cap (0+i*u) (0+j*v), le_max_right 0 B]

theorem long_syllable (st : Y.Stable a t) (ht : 0 < t) (x : Y.X)
    {R : ℝ} {n : ℕ} (large : R/t < n) (i : ℤ) (hi : i ≠ 0) :
    R < Y.disp ((a^n)^i) x := by
  have hi' : (1 : ℝ) ≤ |(i:ℝ)| := by
    have h : (1 : ℤ) ≤ |i| := by have := abs_pos.mpr hi; omega
    exact_mod_cast h
  exact ((div_lt_iff₀ ht).mp large).trans_le
    ((le_mul_of_one_le_left (by positivity) hi').trans (stable_le ((st.pow n).zpow i) x))

/-- The two positive exponents can be chosen independently beyond a
single threshold, and syllables can have either sign. -/
theorem independent_powers (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (ax : Y.AxisLine a γ) (bx : Y.AxisLine b β)
    (st : Y.Stable a t) (su : Y.Stable b t) (ht : 0 < t)
    (disjoint : ∀ e f : ℝ, |e| = 1 → |f| = 1 → ¬ Y.RayMatch γ β e f) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      Function.Injective (FreeGroup.lift (fun i : Bool => if i then b^n else a^m)) := by
  obtain ⟨q,hq,cap⟩ := orbit_products hyp hd ax bx disjoint
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*q+4*D)/t)
  refine ⟨N,fun m hm n hn => free_steps hyp hd.le hq (γ 0) _ ?_ ?_⟩
  · rintro (_|_) i hi
    · exact long_syllable st ht _ (hN.trans_le (Nat.cast_le.mpr hm)) i hi
    exact long_syllable su ht _ (hN.trans_le (Nat.cast_le.mpr hn)) i hi
  have both (i j : ℤ) : gp ((a^m)^i • γ 0) ((b^n)^j • γ 0) (γ 0) ≤ q := by
    rw [← zpow_natCast,← zpow_natCast b,← zpow_mul,← zpow_mul]
    exact cap _ _
  rintro (_|_) i j
  · exact both i j
  exact (gp_comm _ _ _).trans_le (both j i)

variable [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)

include cover seg hyp hd in
theorem outside_power_group (ne : ¬ Group.IsVirtuallyCyclic Y.G)
    (inf : ¬ IsOfFinOrder a) : ∃ h, h ∉ powerGroup a := by
  by_contra! all
  have := powerGroup_cyclic cover seg hyp hd inf
  exact ne (Group.IsVirtuallyCyclic.of_surjective (powerGroup a).subtype
    (fun g => ⟨⟨g,all g⟩,rfl⟩))

include cover seg hyp hd in
theorem conjugate_disjoint (inf : ¬ IsOfFinOrder a) (ax : Y.AxisLine a γ)
    {h : Y.G} (out : h ∉ powerGroup a) (e f : ℝ) (he : |e| = 1) (hf : |f| = 1) :
    ¬ Y.RayMatch γ (fun t => h • γ t) e f := by
  intro matchRay
  exact out ((ends_stabilizer cover seg hyp hd inf ax h).mp
    (shared_ends cover seg hyp hd inf ax (ax.conjugate h) he hf matchRay))

include cover seg hyp hd in
theorem free_conjugates (ne : ¬ Group.IsVirtuallyCyclic Y.G)
    (inf : ¬ IsOfFinOrder a) :
    ∃ h : Y.G, h ∉ powerGroup a ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      Function.Injective (FreeGroup.lift (fun i : Bool => if i then (h*a*h⁻¹)^n else a^m)) := by
  obtain ⟨h,out⟩ := outside_power_group cover seg hyp hd ne inf
  obtain ⟨γ,ax⟩ := axis_exists cover seg hyp hd inf
  obtain ⟨v,pos,st⟩ := positive_length cover seg hyp hd inf
  exact ⟨h,out,independent_powers hyp hd ax (ax.conjugate h) st
    (stable_conjugate st (isConj_iff.mpr ⟨h,rfl⟩)) pos
    (conjugate_disjoint cover seg hyp hd inf ax out)⟩

include cover seg hyp hd in
theorem free_subgroup (ne : ¬ Group.IsVirtuallyCyclic Y.G) :
    ∃ j : Words →* Y.G, Function.Injective j := by
  have : Infinite Y.G := ⟨fun _ => ne inferInstance⟩
  obtain ⟨a,ha⟩ := infinite_order cover seg hyp hd
  obtain ⟨h,_,N,good⟩ := free_conjugates cover seg hyp hd ne ha
  exact ⟨_,good N le_rfl N le_rfl⟩

end Engel.Stage
