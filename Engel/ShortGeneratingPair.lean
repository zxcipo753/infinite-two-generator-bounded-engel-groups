module

public import Engel.DirectedPairs

@[expose] public section

namespace Engel.Stage.TwoPoles
open Subgroup Factors NC
variable {Y : Stage} {σ : Size} {D ρ d R t : ℝ}
    (P : TwoPoles Y (Cp σ) D ρ d R) {K N : Subgroup Y.G}

/-- A nonidentity residue generates the entire prime-order factor. -/
theorem recover_generator {i : Bool} {a : Cp σ} (ne : a ≠ 1)
    (mem : P.f (inc i a) ∈ N) : P.generator i ∈ N := by
  rw [P.syllable] at mem
  by_cases eq : P.generator i = 1
  · rw [eq]; exact N.one_mem
  have pw : (P.generator i)^σ.p = 1 := by
    rw [generator,← map_pow,← map_pow,(cyclic_variety σ).2.2,map_one,map_one]
  apply (zpowers_le.mpr mem)
  rw [mem_zpowers_pow_iff,prime_order σ.prime pw eq]
  apply Nat.Coprime.gcd_eq_one
  apply Nat.Coprime.symm
  apply σ.prime.coprime_iff_not_dvd.mpr
  intro dvd
  apply ne
  apply Multiplicative.toAdd.injective
  have h := (ZMod.natCast_eq_zero_iff a.toAdd.val σ.p).mpr dvd
  rwa [ZMod.natCast_zmod_val] at h

theorem short_generates [Finite K] (norm : P.f.range ≤ normalizer (K : Set Y.G))
    (sub : K ≤ N) {A B : Y.G} (ha : A ∈ N) (hb : B ∈ N)
    (ma : A ∈ K ⊔ P.f.range) (mb : B ∈ K ⊔ P.f.range)
    (fa : IsOfFinOrder A) (fb : IsOfFinOrder B)
    (st : Y.Stable (A*B) t) (pos : 0 < t) (cap : t < 4*(d-R)) :
    K ⊔ P.f.range ≤ N := by
  obtain ⟨q,i,a,b,na,nb,l,r⟩ := P.adjust_pair norm ma mb fa fb st pos cap
  let f := (MulAut.conj (P.f q)).toMonoidHom
  have hq : P.f q ∈ P.f.range := ⟨_,rfl⟩
  have keep : K ≤ N.map f := by
    intro x hx
    refine ⟨_,sub ((mem_normalizer_iff''.mp (norm hq) x).mp hx),?_⟩
    simp only [f,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]; group
  have a' := P.recover_generator na (l.symm.mem keep (mem_map_of_mem f ha))
  have b' := P.recover_generator nb (r.symm.mem keep (mem_map_of_mem f hb))
  have le : P.f.range ≤ N.map f := by
    rw [P.generated]
    cases i
    · exact Bridge.span_le a' b'
    exact Bridge.span_le b' a'
  refine sup_le sub ?_
  intro x hx
  obtain ⟨y,hy,eq⟩ := le (show f x ∈ P.f.range from
    P.f.range.mul_mem (P.f.range.mul_mem hq hx) (P.f.range.inv_mem hq))
  exact (show y = x from (MulAut.conj (P.f q)).injective eq) ▸ hy

end Engel.Stage.TwoPoles
