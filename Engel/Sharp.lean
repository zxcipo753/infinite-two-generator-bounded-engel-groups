module

public import Engel.FiniteLimit

@[expose] public section

/-! The short-pair induction with the shorter inspection interval of Section 11. -/
namespace Engel

def Scales.index (d : Scales) : ℕ := 4*d.R + d.m + d.c + 2

variable {d : Scales} {Y Z : Stage}

theorem pull_three (est : Estimates d Y)
    (exit : ∀ A B, ¬ IsOfFinOrder A → IsConj A B →
      ¬ ∀ j < 3*d.R, ¬ Y.elementary A (W A B j) ∧ Y.energy A (W A B j) ≤ d.U) {f : Y.G →* Z.G} (pass : Passage d Y Z f)
    {a b : Z.G} (hc : IsConj a b)
    (h : ∀ j ≤ 3*d.R, ¬ Z.elementary a (W a b j) ∧ Z.energy a (W a b j) ≤ d.s) :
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

theorem cross_four (est : Estimates d Y) {a b : Y.G} (ha : IsOfFinOrder a)
    (hc : IsConj a b) (h : Y.energy a b ≤ d.s) (i : ℕ) (hi : i ≤ 3*d.R)
    (hg : d.s < Y.energy a (W a b i)) :
    ∃ j ≤ 4*d.R, d.ell ≤ Y.energy a (W a b j) ∧ Y.energy a (W a b j) ≤ 3*d.ell := by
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

/-- Proposition 11.1. There is no added iteration in the descent case. -/
theorem sharp_index (s : Sequence d) (i : ℕ) (a b : (s.Y i).G)
    (ha : IsOfFinOrder a) (hc : IsConj a b) (he : (s.Y i).energy a b ≤ d.s) :
    s.f i (W a b (d.index-1)) = s.f i a := by
  induction i with
  | zero =>
    rw [s.start a ha] at hc ⊢
    obtain ⟨x,hx⟩ := isConj_iff.mp hc
    simp only [mul_one,mul_inv_cancel] at hx
    rw [← hx,W_persist (i := 0) (a := (1 : (s.Y 0).G)) (b := 1) rfl (Nat.zero_le _)]
  | succ i ih =>
    by_cases hall : ∀ j ≤ 3*d.R, ¬ (s.Y (i+1)).elementary a (W a b j) ∧
        (s.Y (i+1)).energy a (W a b j) ≤ d.s
    · obtain ⟨A,B,rfl,rfl,hA,hB,hE⟩ := pull_three (s.est i) (all_exit s i) (s.pass i) hc hall
      rw [← map_W,ih A B hA hB hE]
    push Not at hall
    obtain ⟨j,hj,h⟩ := hall
    by_cases hel : (s.Y (i+1)).elementary a (W a b j)
    · have ht := (s.Y (i+1)).elementary_word _ _ ((s.est _).elementary _ _ hel)
      rw [← W_add] at ht
      rw [W_persist ht (show j + d.c ≤ d.index-1 by unfold Scales.index; omega)]
    obtain ⟨l,hl,h₁,h₂⟩ := cross_four (s.est _) ha hc he j hj (h hel)
    have hfin := Stage.torsion_conj ha ((s.Y _).conj_W _ _ hc l)
    obtain ⟨F,_,hF,hW,hc'⟩ := (s.pass _).filling _ _ ha hfin h₁ h₂
    have hh := pair_filling a (W a b l) _ F hF hW hc'
    rw [← W_add,map_W] at hh
    rw [map_W]
    exact W_persist hh (by unfold Scales.index; omega)

open Filter
variable {p : ℕ}

theorem Sequence.eventual_laws (s : Sequence d) (π : ∀ i, Words →* (s.Y i).G)
    (compat : ∀ i w, s.f i (π i w) = π (i+1) w)
    (tors : ∀ i (a : (s.Y i).G), IsOfFinOrder a → a^p = 1)
    (half : ∀ w i, (s.Y (i+1)).disp (π (i+1) w) (s.Y (i+1)).base ≤
      (s.Y i).disp (π i w) (s.Y i).base / 2)
    {k : ℕ} (hk : d.index ≤ k) :
    (∀ x, ∀ᶠ i in atTop, (π i x)^p = 1) ∧
    (∀ x y, ∀ᶠ i in atTop, W (π i x) (π i y) k = π i x) := by
  have small (w : Words) (δ : ℝ) (hd : 0 < δ) :
      ∀ᶠ i in atTop, (s.Y i).disp (π i w) (s.Y i).base < δ :=
    (decay _ (fun _ => dist_nonneg) (half w)).eventually_lt_const hd
  have finite (w : Words) : ∀ᶠ i in atTop, IsOfFinOrder (π i w) := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (small w (d.s/100) (by linarith [d.pos]))
    apply eventually_atTop.mpr
    refine ⟨N+1,?_⟩
    rintro (_|i) hi
    · omega
    rw [← compat]
    by_contra hn
    obtain ⟨t,ht,hs⟩ := (s.pass i).preimage _ hn
    exact (hN i (by omega)).not_ge (ht.trans (Stage.stable_le hs _))
  refine ⟨fun x => (finite x).mono fun i h => tors i _ h, ?_⟩
  intro a b
  let u := b*a*b⁻¹
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((finite a).and
    ((small a d.s d.pos).and (small u d.s d.pos)))
  refine eventually_atTop.mpr ⟨N+1,?_⟩
  rintro (_|i) hi
  · omega
  obtain ⟨ht,ha,hu⟩ := hN i (by omega)
  have hc : IsConj (π i a) (π i u) :=
    isConj_iff.mpr ⟨π i b,by unfold u; rw [map_mul,map_mul,map_inv]⟩
  have eq := sharp_index s i _ _ ht hc
    (((s.Y i).energy_le _ _ _).trans (max_le ha.le hu.le))
  apply W_persist _ hk
  have hw : W a b d.index = W a u (d.index-1) := by
    calc
      _ = W a b (1 + (d.index-1)) := by rw [show 1 + (d.index-1) = d.index by unfold Scales.index; omega]
      _ = _ := W_add _ _ 1 _
  rw [← map_W,hw,← compat,← compat,map_W]
  exact eq

end Engel
