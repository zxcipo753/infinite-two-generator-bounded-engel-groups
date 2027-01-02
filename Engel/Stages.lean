module

public import Engel.Exit

@[expose] public section

namespace Engel
open Subgroup

/-- Projection bounds for all nonempty, bounded prefixes. -/
structure Estimates (d : Scales) (Y : Stage) : Prop where
  elementary : ∀ a b, Y.elementary a b →
    (⊤ : Subgroup (closure ({a,b} : Set Y.G))).lowerCentralSeries d.c = ⊥
  segments : Y.Segments
  metric_bound : ∃ D : ℝ, 0 < D ∧ 30000*D ≤ d.s ∧ Hyperbolic Y.X D
  lengths : ∀ a, ¬ IsOfFinOrder a → ∃ t, 0 < t ∧ Y.Stable a t
  projections : ∀ a b t, Y.Stable a t → d.s/100 ≤ t → IsConj a b →
    ∃ q g H N M, N + M + 12 ≤ d.R ∧ ∀ r : ℕ, 0 < r →
      (∀ j < r, ¬ Y.elementary a (W a b j) ∧ Y.energy a (W a b j) ≤ d.U) →
        AxisBounds r t q g H N M

structure Passage (d : Scales) (Y Z : Stage) (f : Y.G →* Z.G) : Prop where
  filling : ∀ a b, IsOfFinOrder a → IsOfFinOrder b → d.ell ≤ Y.energy a b →
    Y.energy a b ≤ 3*d.ell → ∃ F : Subgroup Z.G, Finite F ∧ f a ∈ F ∧ f (W a b d.m) ∈ F ∧
      (⊤ : Subgroup F).lowerCentralSeries d.c = ⊥
  preimage : ∀ a, ¬ IsOfFinOrder (f a) → ∃ t, d.s/100 ≤ t ∧ Y.Stable a t
  lifting : ∀ a b (r : ℕ), IsConj a b →
    (∀ j ≤ r, ¬ Z.elementary a (W a b j) ∧ Z.energy a (W a b j) ≤ d.s) →
    ∃ A B, f A = a ∧ f B = b ∧ (IsOfFinOrder A → IsConj A B) ∧
      ∀ j ≤ r, Y.energy A (W A B j) ≤ d.U

variable {d : Scales} {Y Z : Stage}

theorem elementary_map (f : Y.G →* Z.G) {a b : Y.G} (h : Y.elementary a b) :
    Z.elementary (f a) (f b) := by
  let F := closure ({a,b} : Set Y.G)
  have : Group.IsVirtuallyCyclic F := h
  have ht : Group.IsVirtuallyCyclic (F.map f) :=
    Group.IsVirtuallyCyclic.of_surjective _ (f.subgroupMap_surjective F)
  unfold F at ht
  rw [MonoidHom.map_closure, Set.image_insert_eq,Set.image_singleton] at ht
  exact ht

theorem Estimates.growth (est : Estimates d Y) (a b : Y.G) {t : ℝ} (ha : Y.Stable a t)
    (ht : 0 ≤ t) (ht' : t ≤ d.s/100)
    (hb : IsConj a b) (he : d.s ≤ Y.energy a b) :
    (3/2:ℝ)*Y.energy a b ≤ Y.energy a (b*a*b⁻¹) := by
  obtain ⟨D,hd,hs,hyp⟩ := est.metric_bound
  exact (Stage.energy_growth (k := t+10000*D) est.segments hyp hd ha
    (Stage.stable_conjugate ha hb) ht le_rfl (by linarith)).1

theorem small_escape (est : Estimates d Y) {a b : Y.G} {t : ℝ} (ha : Y.Stable a t)
    (ht : 0 ≤ t) (ht' : t ≤ d.s/100)
    (hb : IsConj a b) (h : d.s ≤ Y.energy a b) : d.U < Y.energy a (W a b d.R) := by
  have lower (i : ℕ) : d.s ≤ Y.energy a (W a b i) ∧
      (3/2:ℝ)^i*d.s ≤ Y.energy a (W a b i) := by
    induction i with
    | zero => simpa [W] using h
    | succ i ih =>
      have g := est.growth _ _ ha ht ht' (Y.conj_W _ _ hb i) ih.1
      rw [W, pow_succ', mul_assoc (3/2:ℝ)]
      exact ⟨by linarith [ih.1,d.pos], by linarith [ih.2]⟩
  exact d.growth_cap.trans_le (lower d.R).2

theorem growth_escape (est : Estimates d Y) {a b : Y.G} (ha : IsOfFinOrder a)
    (hb : IsConj a b) (h : d.s ≤ Y.energy a b) : d.U < Y.energy a (W a b d.R) :=
  small_escape est (Stage.stable_zero ha) le_rfl (by linarith [d.pos]) hb h

theorem large_exit (est : Estimates d Y) {a b : Y.G} {t : ℝ} (ha : Y.Stable a t)
    (ht : d.s/100 ≤ t) (hc : IsConj a b) {r : ℕ}
    (bound : ∀ j < r, ¬ Y.elementary a (W a b j) ∧ Y.energy a (W a b j) ≤ d.U) :
    r < d.R := by
  by_contra! hn
  obtain ⟨q,g,H,N,M,size,trace⟩ := est.projections _ _ _ ha ht hc
  exact exit_count (trace r (d.count.trans_le hn) bound) (size.trans hn)

theorem pull_short (est : Estimates d Y)
    (exit : ∀ A B, ¬ IsOfFinOrder A → IsConj A B →
      ¬ ∀ j < 3*d.R, ¬ Y.elementary A (W A B j) ∧ Y.energy A (W A B j) ≤ d.U) {f : Y.G →* Z.G} (pass : Passage d Y Z f)
    {a b : Z.G} (hc : IsConj a b)
    (h : ∀ j ≤ 4*d.R, ¬ Z.elementary a (W a b j) ∧ Z.energy a (W a b j) ≤ d.s) :
    ∃ A B, f A = a ∧ f B = b ∧ IsOfFinOrder A ∧ IsConj A B ∧ Y.energy A B ≤ d.s := by
  obtain ⟨A,B,rfl,rfl,conj,bound⟩ := pass.lifting a b _ hc h
  have ha : IsOfFinOrder A := by
    by_contra hn
    apply exit A (W A B 1) hn (isConj_iff.mpr ⟨B,rfl⟩)
    intro j hj
    rw [← W_add]
    refine ⟨fun he => (h (1+j) (by omega)).1 ?_,bound _ (by omega)⟩
    have he' := elementary_map f he
    rwa [map_W] at he'
  exact ⟨A,B,rfl,rfl,ha,conj ha,le_of_not_gt fun hg =>
    (growth_escape est ha (conj ha) hg.le).not_ge (bound _ (by omega))⟩

theorem cross_scale (est : Estimates d Y) {a b : Y.G} (ha : IsOfFinOrder a)
    (hc : IsConj a b) (h : Y.energy a b ≤ d.s) (i : ℕ) (hi : i ≤ 4*d.R)
    (hg : d.s < Y.energy a (W a b i)) :
    ∃ j ≤ 5*d.R, d.ell ≤ Y.energy a (W a b j) ∧ Y.energy a (W a b j) ≤ 3*d.ell := by
  have hx := growth_escape est ha (Y.conj_W _ _ hc i) hg.le
  rw [← W_add] at hx
  have ex : ∃ j, d.ell ≤ Y.energy a (W a b j) := ⟨_,d.upper.trans hx.le⟩
  classical
  refine ⟨Nat.find ex, (Nat.find_min' ex (d.upper.trans hx.le)).trans (by omega),
    Nat.find_spec ex,?_⟩
  cases he : Nat.find ex with
  | zero => simp only [W]; linarith [d.gap,d.pos]
  | succ j =>
    have hprev := Nat.find_min ex (show j < Nat.find ex by omega)
    rw [W]
    linarith [Y.triple a (W a b j)]

structure Sequence (d : Scales) where
  Y : ℕ → Stage
  f : ∀ i, (Y i).G →* (Y (i+1)).G
  start : ∀ a : (Y 0).G, IsOfFinOrder a → a = 1
  tree : ∀ a t, (Y 0).Stable a t → 0 < t → d.s/100 ≤ t
  est : ∀ i, Estimates d (Y i)
  pass : ∀ i, Passage d (Y i) (Y (i+1)) (f i)

/-- Proposition 10.1, the small positive stable length case. -/
theorem short_exit (s : Sequence d) (i : ℕ) {a b : (s.Y i).G} {t : ℝ}
    (ha : (s.Y i).Stable a t) (ht : 0 < t) (hs : t < d.s/100) (hc : IsConj a b) {r : ℕ}
    (bound : ∀ j < r, ¬ (s.Y i).elementary a (W a b j) ∧ (s.Y i).energy a (W a b j) ≤ d.U) :
    r < 3*d.R := by
  by_contra! hn
  have hR := d.count
  have small : ∀ j ≤ d.R, ¬ (s.Y i).elementary a (W a b j) ∧ (s.Y i).energy a (W a b j) ≤ d.s := by
    intro j hj
    refine ⟨(bound j (by omega)).1,le_of_not_gt fun he => ?_⟩
    have hx := small_escape (s.est i) ha ht.le hs.le ((s.Y i).conj_W _ _ hc j) he.le
    rw [← W_add] at hx
    exact hx.not_ge (bound _ (by omega)).2
  cases i with
  | zero => exact hs.not_ge (s.tree _ _ ha ht)
  | succ i =>
    obtain ⟨A,B,rfl,rfl,_,lifted⟩ := (s.pass i).lifting a b d.R hc small
    have hnt : ¬ IsOfFinOrder (s.f i A) := by
      intro hf
      have ht' := tendsto_nhds_unique (ha (s.Y _).base) (Stage.stable_zero hf (s.Y _).base)
      exact ht.ne' ht'
    obtain ⟨u,hu,hA⟩ := (s.pass i).preimage A hnt
    apply lt_irrefl d.R
    apply large_exit (s.est i) (b := W A B 1) hA hu (isConj_iff.mpr ⟨B,rfl⟩)
    intro j hj
    rw [← W_add]
    refine ⟨fun he => (small (1+j) (by omega)).1 ?_,lifted _ (by omega)⟩
    have he' := elementary_map (s.f i) he
    rwa [map_W] at he'

theorem all_exit (s : Sequence d) (i : ℕ) (a b : (s.Y i).G)
    (ha : ¬ IsOfFinOrder a) (hc : IsConj a b) :
    ¬ ∀ j < 3*d.R, ¬ (s.Y i).elementary a (W a b j) ∧ (s.Y i).energy a (W a b j) ≤ d.U := by
  intro h
  obtain ⟨t,ht,h₁⟩ := (s.est i).lengths a ha
  rcases lt_or_ge t (d.s/100) with hs|hs
  · exact (lt_irrefl _) (short_exit s i h₁ ht hs hc h)
  · have := large_exit (s.est i) h₁ hs hc h
    omega

/-- Proposition 11.1. There is no added iteration in the descent case. -/
theorem uniform_index (s : Sequence d) (i : ℕ) (a b : (s.Y i).G)
    (ha : IsOfFinOrder a) (hc : IsConj a b) (he : (s.Y i).energy a b ≤ d.s) :
    s.f i (W a b (d.n-1)) = s.f i a := by
  induction i with
  | zero =>
    rw [s.start a ha] at hc ⊢
    obtain ⟨x,hx⟩ := isConj_iff.mp hc
    simp only [mul_one,mul_inv_cancel] at hx
    rw [← hx,W_persist (i := 0) (a := (1 : (s.Y 0).G)) (b := 1) rfl (Nat.zero_le _)]
  | succ i ih =>
    by_cases hall : ∀ j ≤ 4*d.R, ¬ (s.Y (i+1)).elementary a (W a b j) ∧
        (s.Y (i+1)).energy a (W a b j) ≤ d.s
    · obtain ⟨A,B,rfl,rfl,hA,hB,hE⟩ := pull_short (s.est i) (all_exit s i) (s.pass i) hc hall
      rw [← map_W,ih A B hA hB hE]
    push Not at hall
    obtain ⟨j,hj,h⟩ := hall
    by_cases hel : (s.Y (i+1)).elementary a (W a b j)
    · have ht := (s.Y (i+1)).elementary_word _ _ ((s.est _).elementary _ _ hel)
      rw [← W_add] at ht
      rw [W_persist ht (show j + d.c ≤ d.n-1 by unfold Scales.n; omega)]
    obtain ⟨l,hl,h₁,h₂⟩ := cross_scale (s.est _) ha hc he j hj (h hel)
    have hfin := Stage.torsion_conj ha ((s.Y _).conj_W _ _ hc l)
    obtain ⟨F,_,hF,hW,hc'⟩ := (s.pass _).filling _ _ ha hfin h₁ h₂
    have hh := pair_filling a (W a b l) _ F hF hW hc'
    rw [← W_add,map_W] at hh
    rw [map_W]
    exact W_persist hh (by unfold Scales.n; omega)

end Engel
