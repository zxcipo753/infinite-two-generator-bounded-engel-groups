module

public import Engel.Parameters

@[expose] public section

/-! A second infinitude argument. A finite quotient on the fixed
generators has a finite multiplication table. Lifting just that table
and the two generators forces a finite stage. This avoids all hypotheses
about births, reflection of conjugacy, and the uniform displacement floor. -/
namespace Engel
open Filter Subgroup
open scoped Topology

variable {k p : ℕ}

theorem finite_collapse {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, Words →* G i)
    (onto : ∀ i, Function.Surjective (π i)) {H : Type} [Group H] [Finite H]
    (q : Words →* H) (surj : Function.Surjective q)
    (kills : ∀ w, q w = 1 → ∀ᶠ i in atTop, π i w = 1) :
    ∀ᶠ i in atTop, Finite (G i) := by
  choose w hw using surj
  have eq (x y : Words) (e : q x = q y) : ∀ᶠ i in atTop, π i x = π i y := by
    simpa only [map_mul,map_inv,mul_inv_eq_one] using
      kills (x*y⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel])
  have mul : ∀ᶠ i in atTop, ∀ x y, π i (w (x*y)) = π i (w x)*π i (w y) := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    simpa only [map_mul] using eq (w (x*y)) (w x*w y) (by rw [map_mul,hw,hw,hw])
  have gen : ∀ᶠ i in atTop, ∀ z : Bool, π i (w (q (FreeGroup.of z))) = π i (FreeGroup.of z) :=
    eventually_all.mpr fun _ => eq _ _ (hw _)
  filter_upwards [mul,gen,kills _ (hw 1)] with i m g e
  let f : H →* G i := { toFun := π i ∘ w, map_one' := e, map_mul' := m }
  have hf : f.comp q = π i := FreeGroup.ext_hom _ _ g
  apply Finite.of_surjective f
  intro y
  obtain ⟨x,rfl⟩ := onto i y
  exact ⟨q x, DFunLike.congr_fun hf x⟩

def eventualKernel {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, Words →* G i) :
    Subgroup Words where
  carrier := {w | ∀ᶠ i in atTop, π i w = 1}
  one_mem' := Eventually.of_forall fun _ => map_one _
  mul_mem' := fun ha hb => (Eventually.and ha hb).mono fun i h => by
    rw [map_mul,h.1,h.2,one_mul]
  inv_mem' := fun ha => Eventually.mono ha fun _ h => by rw [map_inv,h,inv_one]

instance eventualKernel_normal {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, Words →* G i) :
    (eventualKernel π).Normal where
  conj_mem := fun _ hx g => Eventually.mono hx fun _ h => by
    rw [map_mul,map_mul,h,mul_one,map_inv,mul_inv_cancel]

theorem infinite_presentation {G : ℕ → Type} [∀ i, Group (G i)] (π : ∀ i, Words →* G i)
    (onto : ∀ i, Function.Surjective (π i)) (inf : ∀ i, Infinite (G i))
    (hp : ∀ x, ∀ᶠ i in atTop, (π i x)^p = 1)
    (he : ∀ x y, ∀ᶠ i in atTop, W (π i x) (π i y) k = π i x) :
    Infinite (B k p) := by
  let q := QuotientGroup.mk' (eventualKernel π)
  have hq := QuotientGroup.mk'_surjective (eventualKernel π)
  have hpow : ∀ g : Words ⧸ eventualKernel π, g^p = 1 := by
    intro g
    obtain ⟨x,rfl⟩ := hq g
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((hp x).mono fun i hi => by rw [map_pow,hi])
  have law : Law k (Words ⧸ eventualKernel π) := by
    apply (law_iff k).mpr
    intro g h
    obtain ⟨x,rfl⟩ := hq g
    obtain ⟨y,rfl⟩ := hq h
    rw [← map_W,← mul_inv_eq_one,← map_inv,← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr ((he x y).mono fun i hi => by
      rw [map_mul,map_W,map_inv,hi,mul_inv_cancel])
  obtain ⟨f,hf⟩ := descend q hpow law
  constructor
  intro hfin
  have : Finite (Words ⧸ eventualKernel π) := Finite.of_surjective f (by
    intro x
    obtain ⟨w,rfl⟩ := hq x
    exact ⟨_,hf w⟩)
  obtain ⟨i,hi⟩ := (finite_collapse π onto q hq (fun _ e =>
    (QuotientGroup.eq_one_iff _).mp e)).exists
  exact (inf i).not_finite hi

theorem Stage.stable_le {Y : Stage} {t : ℝ} {a : Y.G}
    (h : Y.Stable a t) (x : Y.X) : t ≤ Y.disp a x := by
  have bound (n : ℕ) : Y.disp (a^n) x ≤ n * Y.disp a x := by
    induction n with
    | zero => simp [Stage.disp]
    | succ n ih =>
      rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
      exact (Y.disp_mul _ _ x).trans (add_le_add_left ih _)
  apply le_of_tendsto (h x)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr (by rw [mul_comm]; exact bound n)

variable {d : Scales}

theorem decay (u : ℕ → ℝ) (pos : ∀ n, 0 ≤ u n)
    (half : ∀ n, u (n+1) ≤ u n / 2) : Tendsto u atTop (𝓝 0) := by
  have bound (n : ℕ) : u n ≤ (1/2:ℝ)^n * u 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',mul_assoc]; linarith [half n]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)).mul_const (u 0)
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht pos bound

/-- The passage preimage estimate forces eventual torsion one stage
after a fixed displacement becomes small. No birth assertion is used. -/
theorem Sequence.infinite_B (s : Sequence d) (π : ∀ i, Words →* (s.Y i).G)
    (onto : ∀ i, Function.Surjective (π i))
    (compat : ∀ i w, s.f i (π i w) = π (i+1) w)
    (inf : ∀ i, Infinite (s.Y i).G)
    (tors : ∀ i (a : (s.Y i).G), IsOfFinOrder a → a^p = 1)
    (half : ∀ w i, (s.Y (i+1)).disp (π (i+1) w) (s.Y (i+1)).base ≤
      (s.Y i).disp (π i w) (s.Y i).base / 2)
    (hk : d.n ≤ k) : Infinite (B k p) := by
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
  apply infinite_presentation π onto inf (fun x => (finite x).mono fun i h => tors i _ h)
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
  have eq := uniform_index s i _ _ ht hc
    (((s.Y i).energy_le _ _ _).trans (max_le ha.le hu.le))
  apply W_persist _ hk
  have hw : W a b d.n = W a u (d.n-1) := by
    calc
      _ = W a b (1 + (d.n-1)) := by rw [show 1 + (d.n-1) = d.n by unfold Scales.n; omega]
      _ = _ := W_add _ _ 1 _
  rw [← map_W,hw,← compat,← compat,map_W]
  exact eq

end Engel
