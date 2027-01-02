module

public import Engel.FacingFactors
public import Engel.FinitePoleAction

@[expose] public section

namespace Engel.Stage.TwoPoles
open Factors Subgroup NC
variable {Y : Stage} {σ : Size} {D ρ d R t : ℝ} (P : TwoPoles Y (Cp σ) D ρ d R)
    {K : Subgroup Y.G} {s w : PairFree σ}

theorem zero_rotation (h : Y.Stable (P.f s) 0) (ne : s ≠ 1) :
    ∃ i a, a ≠ 1 ∧ IsConj s (inc i a) := by
  rcases cyclic_reduction s ne with k|⟨z,e,cyc⟩
  · exact k
  obtain ⟨v,pos,st⟩ := P.positive cyc
  exact False.elim <| pos.ne (tendsto_nhds_unique ((stable_conjugate h (conj_image _ e)) Y.base) (st Y.base))

/-- If two torsion rotations have a product of stable length
strictly less than four lower edge lengths, their fixed vertices are adjacent. A nonempty
connecting word gives at least four syllables. -/
theorem adjacent
    (hs : Y.Stable (P.f s) 0) (hw : Y.Stable (P.f w) 0)
    (st : Y.Stable (P.f (s*w)) t) (pos : 0 < t) (cap : t < 4*(d-R)) :
    ∃ (q : PairFree σ) (i : Bool) (a b : Cp σ), a ≠ 1 ∧ b ≠ 1 ∧
      q*s*q⁻¹ = inc i a ∧ q*w*q⁻¹ = inc (!i) b := by
  have sn : s ≠ 1 := by
    rintro rfl
    rw [one_mul] at st
    exact pos.ne (tendsto_nhds_unique (hw Y.base) (st Y.base))
  have wn : w ≠ 1 := by
    rintro rfl
    rw [mul_one] at st
    exact pos.ne (tendsto_nhds_unique (hs Y.base) (st Y.base))
  obtain ⟨i,a,ha,ca⟩ := P.zero_rotation hs sn
  obtain ⟨j,b,hb,cb⟩ := P.zero_rotation hw wn
  obtain ⟨q,v,l,r,firstV,lastV⟩ := facing ca cb
  have co : IsConj (s*w) (inc i a * (v*inc j b*v⁻¹)) := isConj_iff.mpr
    ⟨q,by rw [← l,← r]; group⟩
  have hz := stable_conjugate st (conj_image P.f co)
  by_cases e : v = 1
  · rw [e,one_mul,inv_one,mul_one] at r hz
    have ne : i ≠ j := by
      rintro rfl
      rw [← map_mul (inc i)] at hz
      apply stable_infinite hz pos
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨σ.p,σ.prime.pos,by
        rw [← map_pow,← map_pow,(cyclic_variety σ).2.2,map_one,map_one]⟩
    have eq : j = !i := by cases i <;> cases j <;> simp_all
    exact ⟨q,i,a,b,ha,hb,l,by rwa [← eq]⟩
  obtain ⟨cyc,lenV⟩ := facing_length ha hb e firstV lastV
  have low := (P.speed cyc hz).1
  rw [lenV] at low
  have pe := Nat.pos_of_ne_zero (show len v ≠ 0 from fun h => e (len_zero h))
  have four : (4:ℝ) ≤ ((2*len v+2:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ 2*len v+2 by omega)
  linarith [mul_le_mul_of_nonneg_right four (sub_nonneg.mpr P.gap.le)]

theorem project_rotation [Finite K] (norm : P.f.range ≤ normalizer (K : Set Y.G))
    {g : Y.G} (mem : g ∈ K ⊔ P.f.range) (fin : IsOfFinOrder g) :
    ∃ s : PairFree σ, ModK K g (P.f s) ∧ Y.Stable (P.f s) 0 := by
  obtain ⟨k,hk,_,⟨s,rfl⟩,rfl⟩ := split_normalized norm mem
  have m : k*P.f s*(P.f s)⁻¹ ∈ K := by rwa [mul_inv_cancel_right]
  exact ⟨s,m,(stable_zero fin).finite_factor m (norm ⟨s,rfl⟩)⟩

theorem adjust_pair [Finite K] (norm : P.f.range ≤ normalizer (K : Set Y.G))
    {A B : Y.G}
    (ma : A ∈ K ⊔ P.f.range) (mb : B ∈ K ⊔ P.f.range)
    (fa : IsOfFinOrder A) (fb : IsOfFinOrder B)
    (st : Y.Stable (A*B) t) (pos : 0 < t) (cap : t < 4*(d-R)) :
    ∃ (q : PairFree σ) (i : Bool) (a b : Cp σ), a ≠ 1 ∧ b ≠ 1 ∧
      ModK K (MulAut.conj (P.f q) A) (P.f (inc i a)) ∧
      ModK K (MulAut.conj (P.f q) B) (P.f (inc (!i) b)) := by
  obtain ⟨s,ms,hs⟩ := P.project_rotation norm ma fa
  obtain ⟨w,mw,hw⟩ := P.project_rotation norm mb fb
  have m := ms.mul mw (norm ⟨s,rfl⟩)
  rw [← map_mul] at m
  obtain ⟨q,i,a,b,ha,hb,l,r⟩ := P.adjacent hs hw
    (st.finite_factor m (norm ⟨s*w,rfl⟩)) pos cap
  refine ⟨q,i,a,b,ha,hb,?_,?_⟩
  · rw [← l,map_mul,map_mul,map_inv]
    exact ms.conj (norm ⟨q,rfl⟩)
  rw [← r,map_mul,map_mul,map_inv]
  exact mw.conj (norm ⟨q,rfl⟩)

end Engel.Stage.TwoPoles
