module

public import Engel.RotorExtension
public import Engel.PairExtension

@[expose] public section

namespace Engel
open Subgroup NC SemidirectProduct

/-- The subgroup is fixed before the choice of the normal subgroup
to be extended. -/
def ExtendsFree {G : Type} [Group G] (N : Subgroup G) : Prop :=
  ∃ j : FreeGroup ℕ →* G, Function.Injective j ∧ j.range ≤ N ∧
    ∀ U : Subgroup (FreeGroup ℕ), U.Normal →
      ∃ P : Subgroup G, P.Normal ∧ P.comap j = U

def Rich (G : Type) [Group G] : Prop :=
  ∀ k : ℕ, ∀ N : Subgroup G, N.Normal → (∀ x y, e x y k ∈ N) → ExtendsFree N

theorem enlarge_law {G : Type} [Group G] {k m : ℕ} (h : Law k G) (le : k ≤ m) :
    Law m G := fun x y => e_persist (h x y) le

namespace Cone.Family
variable {Y : Stage} {L : ℝ} {P : Family Y L (10^35)} {r : Size}

theorem rich_pair (big : 21 < r.p) (eqv : P.Equivariant)
    (hyp : Hyperbolic P.upstairs.X (10^5)) (W : P.Index)
    {K : Type} [Group K] (α : Cp r →* MulAut K)
    (i : PairE r α →* Y.G) (inj : Function.Injective i) (im : i.range = P.E W)
    (pull : (P.N W).comap i = (pairMap r α).ker) : Rich Y.G := by
  intro k N norm verbal
  let m := 2*(k+r.c)
  have hm : 0 < m := by unfold m; have := r.two; omega
  have pos : 0 < (-2:ℤ)^m := by
    unfold m
    rw [pow_mul]
    exact pow_pos (by norm_num) _
  let j : PairFree r →* Y.G := i.comp inr
  let a := Lamps.alphabet r m
  let q := QuotientGroup.mk' N
  have law : Law k (Y.G ⧸ N) := by
    intro x y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N x
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_e]
    exact (QuotientGroup.eq_one_iff _).mpr (verbal x y)
  have invisible := Lamps.invisible (q.comp j)
    (enlarge_law law (show k ≤ m by unfold m; omega))
  refine ⟨j.comp a,(inj.comp inr_injective).comp (Lamps.faithful big hm pos),?_,?_⟩
  · rintro _ ⟨w,rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp (invisible (show a w ∈ a.range from ⟨w,rfl⟩))
  intro U nU
  obtain ⟨B,nB,eB⟩ := Lamps.extend big hm pos U
  let π : PairE r α →* PairFree r := rightHom
  let V := (pairMap r α).ker ⊓ B.comap π
  have : V.Normal := inferInstanceAs ((pairMap r α).ker ⊓ B.comap π).Normal
  obtain ⟨D,nD,eq⟩ := extend_model eqv hyp W i inj im V (by rw [pull]; exact inf_le_left)
  have kill : a.range ≤ (fill r).ker :=
    Lamps.invisible (fill r) (enlarge_law ((law_iff r.c).mpr
      (fun x y => W_class x y (variety r).2.1)) (by unfold m; omega))
  refine ⟨D,nD,?_⟩
  ext w
  change inr (a w) ∈ D.comap i ↔ w ∈ U
  rw [eq,mem_inf]
  have zero : inr (a w) ∈ (pairMap r α).ker := by
    rw [MonoidHom.mem_ker,pairMap,map_inr,MonoidHom.mem_ker.mp (kill ⟨w,rfl⟩),map_one]
  rw [and_iff_right zero,← eB]
  rfl

end Cone.Family
end Engel
