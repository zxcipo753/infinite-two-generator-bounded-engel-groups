module

public import Engel.Action
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! Section 5.2. A broken orbit gives a direct route from stable length
to the displacement sublevel estimate. No axis theorem is needed here. -/
namespace Engel.Stage
open Filter
open scoped Topology
variable {Y : Stage} {D k t : ℝ}

def Segments (Y : Stage) : Prop := ∀ x y : Y.X, Chord x y Set.univ

def Stable (Y : Stage) (a : Y.G) (t : ℝ) : Prop :=
  ∀ x : Y.X, Tendsto (fun n : ℕ => Y.disp (a^n) x / n) atTop (𝓝 t)

theorem gp_iso (a : Y.G) (x y z : Y.X) :
    gp (a • x) (a • y) (a • z) = gp x y z := by
  unfold gp; rw [Y.iso,Y.iso,Y.iso]

theorem orbit_bound (hyp : Hyperbolic Y.X D) (hd : 0 < D) {a : Y.G}
    (ht : Y.Stable a t) (x : Y.X) {q : ℝ} (hq : 0 ≤ q)
    (ha : gp (a⁻¹ • x) (a • x) x ≤ q) (hl : 2*q + 4*D < Y.disp a x) :
    Y.disp a x - 2*(q+D) ≤ t := by
  let z : ℕ → Y.X := fun i => a^i • x
  have step (i : ℕ) : dist (z i) (z (i+1)) = Y.disp a x := by
    dsimp [z,disp]
    rw [pow_succ,mul_smul,Y.iso]
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (ht x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hb : Broken z n q D := by
    refine ⟨hd.le,hq,hyp,fun i _ => ?_,fun i _ _ => by rwa [step]⟩
    rw [← gp_iso (a^(i+1))] at ha
    rw [← mul_smul,pow_succ a i,mul_inv_cancel_right,← mul_smul,← pow_succ,← pow_succ] at ha
    exact ha
  have h := hb.distance hn le_rfl
  simp only [step,Finset.sum_const,Nat.card_Ico,Nat.sub_zero,nsmul_eq_mul,
    Nat.cast_zero,sub_zero] at h
  change _ ≤ dist (a^0 • x) (a^n • x) at h
  rw [pow_zero,one_smul] at h
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  change _ ≤ dist x (a^n • x)
  linarith

theorem gp_link (hyp : Hyperbolic Y.X D) {x y z o : Y.X} {r : ℝ}
    (hx : r ≤ gp x z o) (hy : r ≤ gp y z o) : r-D ≤ gp x y o :=
  by linarith [le_min hx hy,hyp x y z o]

/-- Equation (7) with a witness and a smaller additive error. -/
theorem sublevel (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a : Y.G} (ht : Y.Stable a t) (ht₀ : 0 ≤ t) (hk : t+10000*D ≤ k) (x : Y.X) :
    ∃ w, Y.disp a w ≤ k ∧ dist x w ≤ max 0 ((Y.disp a x - k)/2) + 2*D := by
  by_cases h : Y.disp a x ≤ k
  · exact ⟨x,h,by rw [dist_self]; linarith [le_max_left (0:ℝ) ((Y.disp a x-k)/2)]⟩
  let r := (Y.disp a x - k)/2 + 2*D
  have hr : 0 ≤ r := by unfold r; linarith
  have hr' : 2*r + 4*D < Y.disp a x := by unfold r; linarith
  have ha : r ≤ gp (a⁻¹ • x) (a • x) x := by
    by_contra! hq
    have hh := orbit_bound hyp hd ht x hr hq.le hr'
    unfold r at hh; linarith
  obtain ⟨w,_,hw,hw'⟩ := seg x (a • x) r hr (by change _ ≤ Y.disp a x; linarith)
  change dist w (a • x) = Y.disp a x - r at hw'
  have hu : dist x (a⁻¹ • w) = Y.disp a x - r := by
    rw [← Y.iso a x (a⁻¹ • w),smul_inv_smul,dist_comm,hw']
  have h₁ : r ≤ gp (a⁻¹ • w) (a⁻¹ • x) x := by
    unfold gp
    rw [hu,Y.iso,dist_comm w x,hw]
    change r ≤ (_ + Y.disp a⁻¹ x - _) / _
    rw [Y.disp_inv]; linarith
  have h₂ : r ≤ gp w (a • x) x := by
    unfold gp; rw [hw,hw']
    change r ≤ (r + Y.disp a x - _) / _
    linarith
  have h₃ := gp_link hyp h₁ (by rw [gp_comm]; exact ha : r ≤ gp (a • x) (a⁻¹ • x) x)
  have h₄ := gp_link hyp h₃ (show r-D ≤ gp w (a • x) x by linarith)
  refine ⟨w,?_,by rw [hw]; unfold r; linarith [le_max_right (0:ℝ) ((Y.disp a x-k)/2)]⟩
  unfold gp at h₄
  rw [hu, hw,dist_comm (a⁻¹ • w) w] at h₄
  rw [← Y.disp_inv a w]
  change dist w (a⁻¹ • w) ≤ k
  unfold r at h₄
  linarith

theorem two_points (seg : Y.Segments) {a b : Y.G} {x y : Y.X}
    (ha : Y.disp a x ≤ k) (hb : Y.disp b y ≤ k) : Y.energy a b ≤ dist x y + k := by
  have hn := dist_nonneg (x := x) (y := y)
  obtain ⟨w,_,hw,hv⟩ := seg x y (dist x y / 2) (by linarith) (by linarith)
  have h (g : Y.G) (u : Y.X) : Y.disp g w ≤ 2*dist w u + Y.disp g u := by
    unfold disp
    have ht := dist_triangle w (g • u) (g • w)
    rw [Y.iso,dist_comm u w] at ht
    linarith [dist_triangle w u (g • u)]
  apply (Y.energy_le a b w).trans
  rw [dist_comm] at hw
  exact max_le (by linarith [h a x]) (by linarith [h b y])

def gaps (Y : Stage) (a b : Y.G) (k : ℝ) : Set ℝ :=
  {r | ∃ x y : Y.X, Y.disp a x ≤ k ∧ Y.disp b y ≤ k ∧ dist x y = r}

theorem bridge_points (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a b : Y.G} (ha : Y.Stable a t) (hb : Y.Stable b t) (ht : 0 ≤ t)
    (hk : t+10000*D ≤ k) (he : k < Y.energy a b) :
    ∃ x y, Y.disp a x ≤ k ∧ Y.disp b y ≤ k ∧ dist x y ≤ Y.energy a b - k + 5*D := by
  have h : Y.energy a b < Y.energy a b + D := by linarith
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty_iff_nonempty.mpr ⟨Y.base⟩) h
  obtain ⟨x,hx,hxz⟩ := sublevel seg hyp hd ha ht hk z
  obtain ⟨y,hy,hyz⟩ := sublevel seg hyp hd hb ht hk z
  obtain ⟨hz₁,hz₂⟩ := max_lt_iff.mp hz
  refine ⟨x,y,hx,hy,?_⟩
  have h₁ : max 0 ((Y.disp a z-k)/2) ≤ (Y.energy a b + D - k)/2 := max_le (by linarith) (by linarith)
  have h₂ : max 0 ((Y.disp b z-k)/2) ≤ (Y.energy a b + D - k)/2 := max_le (by linarith) (by linarith)
  linarith [dist_triangle x z y,dist_comm x z]

theorem gap_estimate (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a b : Y.G} (ha : Y.Stable a t) (hb : Y.Stable b t) (ht : 0 ≤ t)
    (hk : t+10000*D ≤ k) (he : k < Y.energy a b) :
    Y.energy a b - k ≤ sInf (Y.gaps a b k) ∧ sInf (Y.gaps a b k) ≤ Y.energy a b - k + 60*D := by
  obtain ⟨x,y,hx,hy,hxy⟩ := bridge_points seg hyp hd ha hb ht hk he
  have hm : dist x y ∈ Y.gaps a b k := ⟨x,y,hx,hy,rfl⟩
  have hl : ∀ r ∈ Y.gaps a b k, Y.energy a b - k ≤ r := by
    rintro _ ⟨u,v,hu,hv,rfl⟩
    linarith [two_points seg hu hv]
  exact ⟨le_csInf ⟨_,hm⟩ hl,(csInf_le ⟨_,hl⟩ hm).trans (by linarith)⟩


theorem segment_disp (hyp : Hyperbolic Y.X D) {a : Y.G} {x y w : Y.X}
    (hx : Y.disp a x ≤ k) (hy : Y.disp a y ≤ k)
    (hw : dist x w + dist w y = dist x y) : Y.disp a w ≤ k + 2*D := by
  have low (z : Y.X) (hz : Y.disp a z ≤ k) : (Y.disp a w - k)/2 ≤ gp z (a • w) w := by
    have h := dist_triangle z (a • z) (a • w)
    rw [Y.iso, dist_comm z w] at h
    unfold gp; unfold disp at *
    linarith
  have hh := gp_link hyp (low _ hx) (low _ hy)
  unfold gp at hh
  linarith [dist_comm x w]

theorem near_product (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a b : Y.G} {x y : Y.X} (hx : Y.disp a x ≤ k) (hy : Y.disp b y ≤ k)
    (hxy : dist x y ≤ Y.energy a b - k + 5*D)
    {z : Y.X} (hz : Y.disp a z ≤ k) : gp y z x ≤ 9*D := by
  let S := {w | dist x w + dist w z = dist x z}
  have hs : Chord x z S := by
    intro r hr hr'
    obtain ⟨w,_,h₁,h₂⟩ := seg x z r hr hr'
    exact ⟨w,by show dist x w + dist w z = _; linarith,h₁,h₂⟩
  obtain ⟨w,hw,h⟩ := chord_point hyp hs y
  have he := two_points seg (segment_disp hyp hx hz hw)
    (show Y.disp b y ≤ k + 2*D by linarith)
  unfold gp at *
  linarith [dist_comm x y,dist_comm y w,dist_comm y z,dist_comm x z]

theorem far_apart (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a b : Y.G} (ha : Y.Stable a t) (hb : Y.Stable b t) (ht : 0 ≤ t)
    (hk : t+10000*D ≤ k) (he : 2*k ≤ Y.energy a b)
    {z v : Y.X} (hz : Y.disp a z ≤ k) (hv : Y.disp a v ≤ k) :
    2 * Y.energy a b - k - 46*D ≤ dist z (b • v) := by
  obtain ⟨x,y,hx,hy,hxy⟩ := bridge_points seg hyp hd ha hb ht hk (by linarith)
  have move : 2*Y.energy a b - k - 4*D ≤ Y.disp b x := by
    obtain ⟨u,hu,hu'⟩ := sublevel seg hyp hd hb ht hk x
    have hh := two_points seg hx hu
    rcases le_total 0 ((Y.disp b x-k)/2) with h|h
    · rw [max_eq_right h] at hu'; linarith
    · rw [max_eq_left h] at hu'; linarith
  have turn (g : Y.G) (hg : Y.disp g y ≤ k) (hm : Y.disp g x = Y.disp b x)
      (w : Y.X) (hw : Y.disp a w ≤ k) : gp w (g • x) x ≤ 10*D := by
    have h := dist_triangle y (g • y) (g • x)
    rw [Y.iso,dist_comm y x] at h
    have low : 9*D + D < gp y (g • x) x := by
      unfold gp
      unfold disp at *
      linarith
    exact (gp_turn hyp (near_product seg hyp hd hx hy hxy hw) low).trans (by linarith)
  have h₁ := turn b hy rfl z hz
  have h₂ := turn b⁻¹ ((Y.disp_inv b y).trans_le hy) (Y.disp_inv b x) v hv
  rw [← gp_iso b,smul_inv_smul] at h₂
  rw [gp_comm] at h₁
  have h₃ : 10*D+D < gp (b • x) (b • v) x := by
    rw [gp_comm]
    have hh := gp_side (b • v) (b • x) x
    rw [dist_comm (b • x) x] at hh
    unfold disp at move
    linarith
  have h₄ := gp_turn hyp h₁ h₃
  unfold gp at h₂ h₄
  unfold disp at move
  linarith [dist_comm (b • x) x,dist_comm (b • v) x,
    dist_nonneg (x := x) (y := z),dist_nonneg (x := b • x) (y := b • v)]

theorem energy_growth (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {a b : Y.G} (ha : Y.Stable a t) (hb : Y.Stable b t) (ht : 0 ≤ t)
    (hk : t+10000*D ≤ k) (he : 2*k ≤ Y.energy a b) :
    (3/2:ℝ)*Y.energy a b ≤ Y.energy a (b*a*b⁻¹) ∧
    Y.energy a (b*a*b⁻¹) ≤ 3*Y.energy a b := by
  refine ⟨le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨Y.base⟩) ?_,Y.triple a b⟩
  rintro _ ⟨w,rfl⟩
  obtain ⟨z,hz,hz'⟩ := sublevel seg hyp hd ha ht hk w
  obtain ⟨v,hv,hv'⟩ := sublevel seg hyp hd ha ht hk (b⁻¹ • w)
  have h := far_apart seg hyp hd ha hb ht hk he hz hv
  rw [← Y.iso b (b⁻¹ • w) v,smul_inv_smul] at hv'
  have eq : Y.disp a (b⁻¹ • w) = Y.disp (b*a*b⁻¹) w := by
    unfold disp; rw [← Y.iso b (b⁻¹ • w),smul_inv_smul,mul_smul,mul_smul]
  rw [eq] at hv'
  let u := max (Y.disp a w) (Y.disp (b*a*b⁻¹) w)
  have h₁ : max 0 ((Y.disp a w-k)/2) ≤ max 0 ((u-k)/2) :=
    max_le_max le_rfl (by unfold u; linarith [le_max_left (Y.disp a w) (Y.disp (b*a*b⁻¹) w)])
  have h₂ : max 0 ((Y.disp (b*a*b⁻¹) w-k)/2) ≤ max 0 ((u-k)/2) :=
    max_le_max le_rfl (by unfold u; linarith [le_max_right (Y.disp a w) (Y.disp (b*a*b⁻¹) w)])
  have h₃ := dist_triangle z w (b • v)
  rw [dist_comm z w] at h₃
  change _ ≤ u
  rcases le_total 0 ((u-k)/2) with h'|h'
  · rw [max_eq_right h'] at h₁ h₂
    linarith
  · rw [max_eq_left h'] at h₁ h₂
    linarith


theorem stable_zero {a : Y.G} (h : IsOfFinOrder a) : Y.Stable a 0 := by
  intro x
  let vals : Fin (orderOf a) → ℝ := fun i => Y.disp (a^i.val) x
  obtain ⟨u,hu⟩ := (Set.finite_range vals).bddAbove
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_div_atTop_nhds_zero_nat u)
  · exact fun n => div_nonneg dist_nonneg (Nat.cast_nonneg n)
  · intro n
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact hu ⟨⟨n % orderOf a,Nat.mod_lt _ (orderOf_pos_iff.mpr h)⟩,by
      dsimp [vals]; rw [pow_mod_orderOf]⟩

theorem torsion_conj {a b : Y.G} (ha : IsOfFinOrder a) (hc : IsConj a b) :
    IsOfFinOrder b := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hc
  obtain ⟨r,hr,heq⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,?_⟩
  change ((MulAut.conj g) a)^r = 1
  rw [← map_pow,heq,map_one]

end Engel.Stage
