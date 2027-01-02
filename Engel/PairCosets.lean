module

public import Engel.CosetSeparation
public import Engel.LocalKernels

@[expose] public section

namespace Engel.Bounds
open Real
set_option exponentiation.threshold 4096

theorem coset_scale (u n : ℕ) (rounding : sinh (10^35) ≤ (u:ℝ)) (many : c u ≤ n)
    {d : ℝ} (wide : (L u:ℝ) < 2*d) :
    (invEps u:ℝ)*(10*π*sinh (10^35)) ≤ (n:ℝ)*d := by
  have nn : 0 ≤ d := by linarith [Nat.cast_nonneg (α := ℝ) (L u)]
  have circ : 10*π*sinh (10^35) ≤ 40*(u:ℝ) :=
    (mul_le_mul_of_nonneg_left rounding (by positivity : 0 ≤ 10*π)).trans
      (mul_le_mul_of_nonneg_right (by linarith [pi_lt_four] : 10*π ≤ 40) (by positivity))
  calc
    _ ≤ (invEps u:ℝ)*(40*(u:ℝ)) := mul_le_mul_of_nonneg_left circ (by positivity)
    _ ≤ (c u:ℝ)*d := by
      have k := mul_le_mul_of_nonneg_right wide.le (Nat.cast_nonneg (α := ℝ) u)
      have e := mul_nonneg (Nat.cast_nonneg (α := ℝ) u) nn
      rw [invEps,c,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr many) nn

theorem rounded_scale : sinh (10^35) ≤ (F:ℝ) := by
  have e := Nat.le_ceil (sinh ((10^35:ℕ):ℝ))
  rw [Nat.cast_pow,Nat.cast_ofNat] at e
  unfold F rounded
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact e

end Engel.Bounds

namespace Engel.Stage.Bridge
open Subgroup Factors NC Bounds Real
variable {Y : Stage} {a b : Y.G} {x y l r : Y.X} {σ : Size} {u : ℕ}
    (h : Y.Bridge u a b x y l r) (geo : Geometry Y) (ret : Y.PairData u σ)
    (e : Y.PairEmbedding σ (Y.edgeKernel u a b l r) (h.poles geo ret).f a (W a b (m u-1)))
include h geo ret e

theorem long_coset (cls : σ.c = c u) (rounding : sinh (10^35) ≤ (u:ℝ))
    (g : Y.G) (hg : g ∈ e.i.range) (inf : ¬ IsOfFinOrder g)
    (z : Y.G) (hz : z ∈ e.i.range) (fin : IsOfFinOrder z)
    (ker : g*z⁻¹ ∈ (pairMap σ e.α).ker.map e.i) :
    ∃ t, Y.Stable g t ∧ (invEps u:ℝ)*(10*π*sinh (10^35)) ≤ t := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨t,ht,st⟩ := positive_length geo.cover geo.segments geo.hyperbolic (by norm_num) inf
  obtain ⟨v,rfl⟩ := hg
  obtain ⟨w,rfl⟩ := hz
  have fw : IsOfFinOrder w := by
    obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e.injective (by rw [map_pow,pow,map_one])⟩
  have pull : v*w⁻¹ ∈ (pairMap σ e.α).ker := by
    rw [← e.kernel_pullback,mem_comap,map_mul,map_inv]
    exact ker
  obtain ⟨k,co,cyc,estimate⟩ := h.syllable_length geo ret cls (e.difference v) st ht
  have many := long_preimage fw pull co cyc
  rw [cls] at many
  exact ⟨t,st,(coset_scale u (len k) rounding many.le (h.allowance geo).2.2).trans
    (estimate k co cyc).1⟩

theorem local_model (P : Cone.Family Y (invEps u) (10^35)) (U : P.Index)
    (stab : e.i.range = P.E U) (local_eq : P.N U = (pairMap σ e.α).ker.map e.i) :
    P.Presentation U σ := by
  refine ⟨_,h.kernel_finite geo ret,e.α,a,e.norm,e.action,Or.inr
    ⟨e.i,W a b (m u-1),e.injective,stab,local_eq.symm ▸ e.kernel_pullback,?_⟩⟩
  dsimp only
  rw [e.left,e.second]
  exact ⟨rfl,e.conjugator⟩

end Engel.Stage.Bridge
