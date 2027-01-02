module

public import Engel.AxialPresentation

@[expose] public section

namespace Engel.Bounds
open Real

theorem axial_scale (u p : ℕ) (rounding : sinh (10^35) ≤ (u:ℝ)) (hp : P u ≤ p) :
    (invEps u:ℝ)*(10*π*sinh (10^35)) ≤ (p:ℝ)*(1/((invEps u:ℝ)*cutoff (10^15))) := by
  have pos : (0:ℝ) < invEps u := lt_of_lt_of_le (by norm_num) (width u)
  have pc : 0 < cutoff (10^15) := by unfold cutoff; positivity
  have circ : 10*π*sinh (10^35) ≤ 40*(u:ℝ) :=
    (mul_le_mul_of_nonneg_left rounding (by positivity : 0 ≤ 10*π)).trans
      (mul_le_mul_of_nonneg_right (by linarith [pi_lt_four] : 10*π ≤ 40) (by positivity))
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have le : 10^6 * 2^(10^20 : ℕ) * u * invEps u^2 ≤ p := (Nat.le_add_right _ _).trans hp
  have cap : (10:ℝ)^6 * cutoff (10^15) * u * (invEps u:ℝ)^2 ≤ p := by
    unfold cutoff
    rw [show 100000*(10:ℕ)^15 = 10^20 by decide]
    exact_mod_cast le
  calc
    _ ≤ (invEps u:ℝ)*(40*u)*((invEps u:ℝ)*cutoff (10^15)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left circ pos.le) (by positivity)
    _ = 40 * cutoff (10^15) * u * (invEps u:ℝ)^2 := by ring
    _ ≤ _ := le_trans (by gcongr; norm_num) cap

end Engel.Bounds

namespace Engel.Stage
open Subgroup NC Bounds Real
variable {Y : Stage} {E : Subgroup Y.G} {σ : Size} {u : ℕ}

theorem axial_input (geo : Geometry Y) (hist : History σ.c σ.p Y.G)
    (he : E ∈ Y.Axials (10^31)) : Nonempty (AxisEmbedding σ E) := by
  have := geo.proper
  have := geo.discrete
  obtain ⟨g,t,ht,st,_,rfl⟩ := he
  have inf := stable_infinite st ht
  have := powerGroup_cyclic geo.cover geo.segments geo.hyperbolic (by norm_num) inf
  have : Infinite (powerGroup g) := ⟨fun h => inf (finite_order _ g (powerGroup_self g))⟩
  exact axial_embedding hist

namespace AxialModel
variable (e : AxisEmbedding σ E)
include e

def N := (axialMap σ e.α).ker.map e.i

theorem pullback : (N e).comap e.i = (axialMap σ e.α).ker := by
  ext z
  constructor
  · rintro ⟨v,hv,eq⟩
    exact e.inj eq ▸ hv
  intro h
  exact ⟨z,h,rfl⟩

theorem local_model (P : Cone.Family Y (invEps u) (10^35)) (U : P.Index)
    (stab : E = P.E U) (local_eq : P.N U = N e) : P.Presentation U σ :=
  ⟨_,e.finite,e.α,e.t,e.norm,e.action,Or.inl
    ⟨e.i,e.inj,e.im.trans stab,by rw [local_eq,pullback]⟩⟩

theorem coordinate (v : AxialE σ e.α) (inf : ¬ IsOfFinOrder (e.i v)) :
    v.right.toAdd ≠ 0 := by
  have := e.finite
  intro h
  apply inf
  rw [e.formula,h,zpow_zero,mul_one]
  exact finite_order _ _ v.left.property

theorem multiple (v : AxialE σ e.α) (inf : ¬ IsOfFinOrder (e.i v))
    {z : Y.G} (mem : z ∈ E) (fin : IsOfFinOrder z) (ker : e.i v*z⁻¹ ∈ N e) :
    (σ.p:ℝ) ≤ |(v.right.toAdd:ℝ)| := by
  rw [← e.im] at mem
  obtain ⟨w,rfl⟩ := mem
  have fw : IsOfFinOrder w := by
    obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e.inj (by rw [map_pow,pow,map_one])⟩
  have h : v*w⁻¹ ∈ (axialMap σ e.α).ker := by
    rw [← pullback,mem_comap,map_mul,map_inv]; exact ker
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at h
  have eq : reduce σ v.right = reduce σ w.right := congrArg SemidirectProduct.right h
  rw [axial_kernel σ e.α w fw,map_one] at eq
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v.right.toAdd σ.p).mp
    (congrArg Multiplicative.toAdd eq)
  have dvd : σ.p ∣ v.right.toAdd.natAbs := ⟨a.natAbs,by rw [ha,Int.natAbs_mul,Int.natAbs_natCast]⟩
  have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (coordinate e v inf)) dvd
  rw [← Int.cast_abs,← Int.natCast_natAbs]
  exact_mod_cast le

theorem stable_multiple (v : AxialE σ e.α) {t : ℝ} (st : Y.Stable e.t t) :
    Y.Stable (e.i v) (|(v.right.toAdd:ℝ)| * t) := by
  have := e.finite
  apply (st.zpow v.right.toAdd).finite_factor (K := e.K)
  · rw [e.formula,mul_inv_rev,mul_inv_cancel_left]; exact e.K.inv_mem v.left.property
  rw [e.formula]
  exact (normalizer _).mul_mem (le_normalizer v.left.property) ((normalizer _).zpow_mem e.norm _)

theorem long_coset (hp : P u ≤ σ.p) (rounding : sinh (10^35) ≤ (u:ℝ))
    (floor : ∀ a, ¬ IsOfFinOrder a → ∃ t, Y.Stable a t ∧
      1/((invEps u:ℝ)*cutoff (10^15)) ≤ t)
    (g : Y.G) (hg : g ∈ E) (inf : ¬ IsOfFinOrder g)
    (z : Y.G) (hz : z ∈ E) (fin : IsOfFinOrder z) (ker : g*z⁻¹ ∈ N e) :
    ∃ t, Y.Stable g t ∧ (invEps u:ℝ)*(10*π*sinh (10^35)) ≤ t := by
  rw [← e.im] at hg
  obtain ⟨v,rfl⟩ := hg
  obtain ⟨t,st,b⟩ := floor _ e.inf
  have le := multiple e v inf hz fin ker
  exact ⟨_,stable_multiple e v st,(axial_scale u σ.p rounding hp).trans
    (mul_le_mul le b (by unfold cutoff; positivity) (abs_nonneg _))⟩

end AxialModel
end Engel.Stage
