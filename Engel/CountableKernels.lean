module

public import Engel.RichSequence

@[expose] public section

namespace Engel
open Subgroup Filter
variable {M H : Type} [Group M] [Group H] {k p : ℕ}

def KernelCopies (q : M →* H) : Prop :=
  ∀ (C : Type) [Group C] [Countable C], ∃ L : Subgroup M, ∃ _ : L.Normal, L ≤ q.ker ∧
    ∃ v : C →* q.ker ⧸ (L.subgroupOf q.ker), Function.Injective v

theorem RichImage.extension (r : RichImage M) (q : M →* H) (law : Law k H) :
    ExtendsFree q.ker := by
  obtain ⟨G,gr,φ,o,R⟩ := r
  have n : (q.ker.map φ).Normal := Subgroup.Normal.map inferInstance φ o
  have verbal : ∀ x y, e x y k ∈ q.ker.map φ := by
    intro x y
    obtain ⟨u,rfl⟩ := o x
    obtain ⟨v,rfl⟩ := o y
    exact ⟨e u v k,MonoidHom.mem_ker.mpr (by rw [map_e,law]),map_e φ _ _ _⟩
  obtain ⟨j,inj,into,extend⟩ := R k _ n verbal
  obtain ⟨f,eq⟩ := lift_words j (φ.comp q.ker.subtype)
    (by rw [MonoidHom.range_comp,range_subtype]; exact into)
  let t := q.ker.subtype.comp f
  have agree : φ.comp t = j := eq
  refine ⟨t,fun x y h => inj (by rw [← agree]; exact congrArg φ h),?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact (f w).property
  intro U nU
  obtain ⟨N,nN,pull⟩ := extend U nU
  exact ⟨N.comap φ,inferInstance,by rw [Subgroup.comap_comap,agree,pull]⟩

theorem ExtendsFree.copies {q : M →* H} (h : ExtendsFree q.ker) : KernelCopies q := by
  obtain ⟨j,_,inside,ext⟩ := h
  intro C gr cnt
  exact kernel_quotient q.ker (MonoidHom.id _) j (by simpa using inside) ext C

theorem RichImage.copies (r : RichImage M) (q : M →* H) (law : Law k H) :
    KernelCopies q := (r.extension q law).copies

namespace Bounds
variable [Group.IsFinitelyPresented M]

theorem rich_limit (t : LargePrime (P F)) (q : M →* (series t).Limit)
    (onto : Function.Surjective q) : RichImage M := by
  obtain ⟨i,⟨φ,o⟩,hi⟩ := ((stage_cover (series t) q onto).and (eventually_gt_atTop 0)).exists
  exact ((series_tail t).2.1 i hi).preimage φ o

theorem rich_presented (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (q : M →* B k p) (onto : Function.Surjective q) : RichImage M := by
  let t : LargePrime (P F) := ⟨p,hp,big⟩
  obtain ⟨v,o,_⟩ := (series t).presented_surjection (comparison.1.le.trans hk)
  exact rich_limit t (v.comp q) (o.comp onto)

theorem copies_limit (t : LargePrime (P F)) (q : M →* (series t).Limit)
    (onto : Function.Surjective q) : KernelCopies q :=
  (rich_limit t q onto).copies q ((series t).limit_law le_rfl)

theorem copies_presented (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (q : M →* B k p) (onto : Function.Surjective q) : KernelCopies q :=
  (rich_presented hp big hk q onto).copies q (law_B k p)

theorem copies_free {I : Type} [Nontrivial I] (hk : n F ≤ k)
    (q : M →* RelFree I k) (onto : Function.Surjective q) : KernelCopies q := by
  obtain ⟨p,big,hp⟩ := prime_above (P F)
  obtain ⟨v,o⟩ := relatively_free_onto I k p
  exact (rich_presented hp big hk (v.comp q) (o.comp onto)).copies q (relatively_free_law I k)

theorem copies_ordinary (hk : n F ≤ k) (q : M →* Diagonal k)
    (onto : Function.Surjective q) : KernelCopies q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (diagonal_cover q onto)
  obtain ⟨p,le,hp⟩ := prime_above (max N (P F))
  obtain ⟨a,b⟩ := max_lt_iff.mp le
  obtain ⟨g,o⟩ := hN p a.le hp
  exact (rich_presented hp b hk g o).copies q (diagonal_law k)

theorem copies_perfect (q : M →* (primeMap series).range)
    (onto : Function.Surjective q) : KernelCopies q := by
  have := large_infinite (P F)
  obtain ⟨p,e⟩ := (prime_covers series q onto).exists
  obtain ⟨i,⟨φ,o⟩,hi⟩ := (e.and (eventually_gt_atTop 0)).exists
  exact (((series_tail p).2.1 i hi).preimage φ o).copies q
    (perfect_all_primes series (k := scales.index) le_rfl).2.2.2.1

theorem copies_residual (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (index : (residual (B k p)).FiniteIndex)
    (q : M →* residual (B k p)) (onto : Function.Surjective q) : KernelCopies q := by
  let t : LargePrime (P F) := ⟨p,hp,big⟩
  have := (series t).perfect
  obtain ⟨v,o,_⟩ := (series t).presented_surjection (comparison.1.le.trans hk)
  have image := rich_limit t ((v.comp (residual (B k p)).subtype).comp q)
    ((residual_onto hp (series t).limit_power v o).comp onto)
  apply image.copies (k := k)
  intro x y
  apply (residual (B k p)).subtype_injective
  rw [map_e,law_B,map_one]

end Bounds
end Engel
