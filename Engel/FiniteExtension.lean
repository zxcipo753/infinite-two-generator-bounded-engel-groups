module

public import Engel.TurnPhase
public import Engel.AxisSequence

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y : Stage} {K H E : Subgroup Y.G} {g z : Y.G} {t : ℝ}

/-- The positive stable length spectrum, before taking its infimum. -/
def spectrum (Y : Stage) (E : Subgroup Y.G) : Set ℝ :=
  {t | 0 < t ∧ ∃ g ∈ E, Y.Stable g t}

noncomputable def systole (Y : Stage) (E : Subgroup Y.G) := sInf (Y.spectrum E)

/-- If powers agree modulo a fixed finite subgroup then two entries
of the difference sequence coincide. Cancelling gives an exact common power. -/
theorem same_power [Finite K] (h : ∀ n : ℕ, g^n * (z^n)⁻¹ ∈ K) :
    ∃ n : ℕ, 0 < n ∧ g^n = z^n := by
  let a : ℕ → K := fun n => ⟨_,h n⟩
  have bad : ¬ Function.Injective a := fun inj => (inferInstance : Infinite ℕ).not_finite
    (Finite.of_injective _ inj)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,ne⟩ := bad
  obtain ⟨i,j,lt,e⟩ : ∃ i j, i < j ∧ a i = a j :=
    (lt_or_gt_of_ne ne).elim (fun l => ⟨_,_,l,eq⟩) (fun l => ⟨_,_,l,eq.symm⟩)
  have b : g^i * (z^i)⁻¹ = g^j * (z^j)⁻¹ := congrArg Subtype.val e
  refine ⟨j-i,by omega,?_⟩
  apply mul_left_cancel (a := g^i)
  rw [← pow_add,Nat.add_sub_of_le lt.le]
  calc
    g^j = g^j * (z^j)⁻¹ * z^j := by group
    _ = g^i * (z^i)⁻¹ * z^j := by rw [b]
    _ = g^i * z^(j-i) := by
      conv_lhs => rhs; rw [← Nat.add_sub_of_le lt.le,pow_add]
      group

theorem Stable.finite_factor [Finite K] (st : Y.Stable g t)
    (hk : g*z⁻¹ ∈ K) (hz : z ∈ normalizer (K : Set Y.G)) : Y.Stable z t := by
  have all (n : ℕ) : g^n*(z^n)⁻¹ ∈ K := by
    induction n with
    | zero => simp
    | succ n ih =>
      have m := (mem_normalizer_iff.mp hz _).mp ih
      have e : g^(n+1)*(z^(n+1))⁻¹ = (g*z⁻¹)*(z*(g^n*(z^n)⁻¹)*z⁻¹) := by
        rw [pow_succ',pow_succ' z]
        group
      rw [e]
      exact K.mul_mem hk m
  obtain ⟨n,hn,e⟩ := same_power all
  obtain ⟨v,_,h⟩ := stable_exists z
  have eq := st.pow n
  rw [e] at eq
  have eq' : (n:ℝ)*t = n*v := tendsto_nhds_unique (eq Y.base) (h.pow n Y.base)
  rwa [mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity) eq']

theorem finite_extension_spectrum [Finite K] (le : H ≤ E)
    (norm : H ≤ normalizer (K : Set Y.G))
    (decomp : ∀ g ∈ E, ∃ k ∈ K, ∃ z ∈ H, g = k*z) : Y.spectrum E = Y.spectrum H := by
  ext t
  constructor
  · rintro ⟨hp,g,hg,st⟩
    obtain ⟨k,hk,z,hz,rfl⟩ := decomp g hg
    exact ⟨hp,z,hz,st.finite_factor (by rwa [mul_inv_cancel_right]) (norm hz)⟩
  rintro ⟨hp,g,hg,st⟩
  exact ⟨hp,g,le hg,st⟩

theorem spectrum_conjugate (E : Subgroup Y.G) (a : Y.G) :
    Y.spectrum (E.map (MulAut.conj a).toMonoidHom) = Y.spectrum E := by
  ext t
  constructor
  · rintro ⟨hp,_,⟨g,hg,rfl⟩,st⟩
    exact ⟨hp,g,hg,stable_conjugate st (isConj_iff.mpr ⟨a,rfl⟩).symm⟩
  rintro ⟨hp,g,hg,st⟩
  exact ⟨hp,_,⟨g,hg,rfl⟩,stable_conjugate st (isConj_iff.mpr ⟨a,rfl⟩)⟩

/-- The systole bounds in Section 7 from the row bounds for each
positive translation and the two-syllable example. -/
theorem systole_bounds {d R : ℝ} (hr : R < d)
    (lower : ∀ t ∈ Y.spectrum E, ∃ k : ℕ, 2 ≤ k ∧ k*(d-R) ≤ t)
    (pair : ∃ t ∈ Y.spectrum E, t ≤ 2*(d+R)) :
    2*(d-R) ≤ Y.systole E ∧ Y.systole E ≤ 2*(d+R) := by
  obtain ⟨t,ht,hi⟩ := pair
  have b (u) (hu : u ∈ Y.spectrum E) : 2*(d-R) ≤ u := by
    obtain ⟨k,hk,h⟩ := lower u hu
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (2:ℝ) ≤ k)
      (sub_nonneg.mpr hr.le)).trans h
  exact ⟨le_csInf ⟨t,ht⟩ b,(csInf_le ⟨_,fun _ => b _⟩ ht).trans hi⟩

end Engel.Stage
