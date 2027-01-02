module

public import Engel.ReducedProduct

@[expose] public section

namespace Engel
open Subgroup Filter

def ordinaryMap (P k : ℕ) :=
  diagonalMap (fun p : LargePrime P => PresentedGroup.mk (rels k p.val))

theorem ordinary_kernel (P k : ℕ) : (ordinaryMap P k).ker = tailKernel k := by
  ext w
  rw [MonoidHom.mem_ker,ordinaryMap,diagonal_eq]
  constructor
  · intro h
    have fin : {p : LargePrime P | PresentedGroup.mk (rels k p.val) w ≠ 1}.Finite := h
    obtain ⟨r,hr⟩ := (fin.image (fun p => p.val)).bddAbove
    change ∀ᶠ p : ℕ in atTop, p.Prime → PresentedGroup.mk (rels k p) w = 1
    filter_upwards [eventually_gt_atTop P,eventually_gt_atTop r] with p hp hpr pr
    by_contra bad
    exact hpr.not_ge (hr ⟨⟨p,pr,hp⟩,bad,rfl⟩)
  intro h
  obtain ⟨r,hr⟩ := eventually_atTop.mp (show ∀ᶠ p : ℕ in atTop, p.Prime →
    PresentedGroup.mk (rels k p) w = 1 from h)
  filter_upwards [large_except P r] with p hp
  exact hr p.val hp.le p.property.1

theorem ordinary_range (P k : ℕ) :
    ∃ e : Diagonal k ≃* (ordinaryMap P k).range, ∀ w : Words,
      (e (QuotientGroup.mk w)).val = ordinaryMap P k w := by
  exact ⟨(QuotientGroup.quotientMulEquivOfEq (ordinary_kernel P k).symm).trans
    (QuotientGroup.quotientKerEquivRange _),fun _ => rfl⟩

def lawRelations (I : Type) (k : ℕ) : Set (FreeGroup I) := {w | ∃ x y, e x y k = w}

abbrev RelFree (I : Type) (k : ℕ) := PresentedGroup (lawRelations I k)

theorem relatively_free_law (I : Type) (k : ℕ) : Law k (RelFree I k) := by
  intro x y
  obtain ⟨a,rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨b,rfl⟩ := PresentedGroup.mk_surjective _ y
  rw [← map_e]
  exact PresentedGroup.one_of_mem ⟨a,b,rfl⟩

theorem relatively_free_onto (I : Type) [Nontrivial I] (k p : ℕ) :
    ∃ q : RelFree I k →* B k p, Function.Surjective q := by
  classical
  obtain ⟨x,y,ne⟩ := exists_pair_ne I
  let v : Bool → I := fun i => if i then x else y
  let t : FreeGroup I →* B k p :=
    FreeGroup.lift (fun i => PresentedGroup.of (decide (i = x)))
  have h : normalClosure (lawRelations I k) ≤ t.ker := by
    apply normalClosure_le_normal
    rintro _ ⟨a,b,rfl⟩
    change t (e a b k) = 1
    rw [map_e,law_B]
  let q : RelFree I k →* B k p := QuotientGroup.lift _ t h
  have eq : (q.comp (PresentedGroup.mk _)).comp (FreeGroup.lift (FreeGroup.of ∘ v)) =
      PresentedGroup.mk (rels k p) := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    change t (FreeGroup.of (v i)) = PresentedGroup.of i
    cases i <;> simp [t,v,Ne.symm ne]
  refine ⟨q,fun a => ?_⟩
  obtain ⟨w,rfl⟩ := PresentedGroup.mk_surjective _ a
  exact ⟨PresentedGroup.mk _ (FreeGroup.lift (FreeGroup.of ∘ v) w),DFunLike.congr_fun eq w⟩

theorem relatively_free_cover {M I : Type} [Group M] [Group.IsFinitelyPresented M]
    [Nontrivial I] {d : Scales} {k p b : ℕ} (s : MarkedSequence d p b) (hk : d.index ≤ k)
    (f : M →* RelFree I k) (hf : Function.Surjective f) :
    ∀ᶠ i in atTop, ∃ u : M →* (s.Y i).G, Function.Surjective u := by
  obtain ⟨q,hq⟩ := relatively_free_onto I k p
  obtain ⟨r,hr,_⟩ := s.presented_surjection hk
  exact stage_cover s ((r.comp q).comp f) ((hr.comp hq).comp hf)

end Engel
