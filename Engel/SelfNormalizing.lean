module

public import Engel.AdjacentRotations

@[expose] public section

namespace Engel.Stage.TwoPoles
open Subgroup Factors NC
variable {Y : Stage} {σ : Size} {D ρ d R : ℝ}
    (P : TwoPoles Y (Cp σ) D ρ d R) {K : Subgroup Y.G}

def generator (j : Bool) := P.f (inc j (.ofAdd 1))

theorem syllable (j : Bool) (a : Cp σ) : P.f (inc j a) = P.generator j ^ a.toAdd.val := by
  unfold generator
  rw [← map_pow,← map_pow]
  have e : (Multiplicative.ofAdd (1 : ZMod σ.p))^a.toAdd.val = a := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_ofAdd,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  rw [e]

theorem generated : P.f.range = closure ({P.generator false,P.generator true} : Set Y.G) := by
  let H := closure ({P.generator false,P.generator true} : Set Y.G)
  have sub (j) : P.generator j ∈ H := by cases j <;> apply Subgroup.subset_closure <;> simp
  refine le_antisymm ?_ (Bridge.span_le ⟨_,rfl⟩ ⟨_,rfl⟩)
  rintro _ ⟨w,rfl⟩
  change P.f w ∈ H
  obtain ⟨n,a,hz,e⟩ := start_spelling false w
  rw [← e]
  clear e hz
  induction n with
  | zero => rw [partialProd,map_one]; exact H.one_mem
  | succ n ih =>
    rw [partialProd,map_mul,P.syllable]
    exact H.mul_mem ih (H.pow_mem (sub _) _)

theorem generator_torsion (i) : IsOfFinOrder (P.generator i) := by
  unfold generator
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨σ.p,σ.prime.pos,by
    rw [← map_pow,← map_pow,(cyclic_variety σ).2.2,map_one,map_one]⟩

theorem short_product :
    ∃ t, 0 < t ∧ Y.Stable (P.generator false * P.generator true) t ∧ t ≤ 2*(d+R) := by
  have ne : (Multiplicative.ofAdd 1 : Cp σ) ≠ 1 :=
    fun e => one_ne_zero (α := ZMod σ.p) (congrArg Multiplicative.toAdd e)
  obtain ⟨cyc,sz⟩ := cross_word (i := false) ne ne
  obtain ⟨t,pos,st⟩ := P.positive cyc
  have cap := (P.speed cyc st).2
  rw [sz,Nat.cast_ofNat] at cap
  rw [map_mul] at st
  exact ⟨t,pos,st,cap⟩

variable (geo : Geometry Y) (hist : History σ.c σ.p Y.G) [Finite K]
    (norm : P.f.range ≤ normalizer (K : Set Y.G))
    (largest : ∀ N : Subgroup Y.G, Finite N → P.f.range ≤ normalizer (N : Set Y.G) → N ≤ K)
include geo hist norm largest

theorem permuted {h : Y.G} (nh : h ∈ normalizer (K : Set Y.G))
    {i : Bool} {m n : ℕ}
    (ea : ModK K (MulAut.conj h (P.generator false)) (P.generator i ^ m))
    (eb : ModK K (MulAut.conj h (P.generator true)) (P.generator (!i) ^ n)) : h ∈ K := by
  obtain ⟨_,pos,st,_⟩ := P.short_product
  have ng (j) : P.generator j ∈ normalizer (K : Set Y.G) := norm ⟨_,rfl⟩
  have applyPow := fun {g : Y.G} (hg : g ∈ normalizer (K : Set Y.G)) =>
    @power_action_kernel Y σ K (P.generator false) (P.generator true) g geo hist
      inferInstance (by rw [← P.generated]; exact largest) (ng false) (ng true) hg
      (P.generator_torsion false) (P.generator_torsion true) (stable_infinite st pos)
  cases i
  · exact applyPow nh ea eb
  have mem : h^2 ∈ K := applyPow ((normalizer _).pow_mem nh 2)
    (ModK.rotate_twice nh (ng false) ea eb) (ModK.rotate_twice nh (ng true) eb ea)
  have fin := IsOfFinOrder.of_pow (finite_order K _ mem) (by decide : 2 ≠ 0)
  exact odd_root K (odd σ) (torsion_power hist h fin) mem

/-- Conjugating the two rotations preserves their product length.
After one common adjustment they act at the same two vertices,
possibly exchanged. The odd exponent rules out that exchange. -/
theorem self_normalizing (gap : 3*R < d) {g : Y.G}
    (ng : g ∈ normalizer ((K ⊔ P.f.range : Subgroup Y.G) : Set Y.G)) :
    g ∈ K ⊔ P.f.range := by
  have nk := normalizes_radical norm largest ng
  have mem (i) : MulAut.conj g (P.generator i) ∈ K ⊔ P.f.range :=
    (mem_normalizer_iff.mp ng _).mp
      ((show P.f.range ≤ K ⊔ P.f.range from le_sup_right) ⟨_,rfl⟩)
  have fin (i) : IsOfFinOrder (MulAut.conj g (P.generator i)) :=
    torsion_conj (Y := Y) (P.generator_torsion i) (isConj_iff.mpr ⟨g,rfl⟩)
  obtain ⟨t,pos,st,cap⟩ := P.short_product
  have moved : Y.Stable (MulAut.conj g (P.generator false) * MulAut.conj g (P.generator true)) t := by
    rw [← map_mul]
    exact stable_conjugate st (isConj_iff.mpr ⟨g,rfl⟩)
  obtain ⟨q,i,a,b,_,_,l,r⟩ := P.adjust_pair norm (mem false) (mem true) (fin false)
    (fin true) moved pos (by linarith)
  rw [P.syllable,← MulAut.mul_apply,← map_mul] at l r
  have u : P.f q ∈ P.f.range := ⟨q,rfl⟩
  have m := P.permuted geo hist norm largest ((normalizer _).mul_mem (norm u) nk) l r
  have h := (K ⊔ P.f.range : Subgroup Y.G).mul_mem
    ((show P.f.range ≤ K ⊔ P.f.range from le_sup_right) (P.f.range.inv_mem u))
    ((show K ≤ K ⊔ P.f.range from le_sup_left) m)
  rwa [inv_mul_cancel_left] at h

end Engel.Stage.TwoPoles
