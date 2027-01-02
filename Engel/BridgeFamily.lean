module

public import Engel.TransportedModels
public import Engel.RetainedHulls

@[expose] public section

namespace Engel.Stage
open Bounds Subgroup NC
variable {Y : Stage} {u : ℕ} {a b : Y.G} {x y l r : Y.X} {σ : Size}

/-- Use the actual marks of every admissible bridge. No candidate
list or choice of its representatives is an input. -/
def pairGroup (Y : Stage) (u : ℕ) (a b : Y.G) (l r : Y.X) : Subgroup Y.G :=
  Y.edgeKernel u a b l r ⊔ Y.pairSpan (m u) a b

def pairsAt (Y : Stage) (u : ℕ) : Set (Subgroup Y.G) :=
  {E | ∃ a b x y l r, Y.Bridge u a b x y l r ∧ Y.energy a b ≤ 3*unitLength u ∧
    E = Y.pairGroup u a b l r}

theorem conjugate_move (g a : Y.G) (v : Y.X) :
    Y.disp (MulAut.conj g a) (g • v) = Y.disp a v := by
  rw [disp,MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,Y.iso]
  rfl

theorem conjugate_energy (g a b : Y.G) :
    Y.energy (MulAut.conj g a) (MulAut.conj g b) = Y.energy a b := by
  unfold energy
  congr 1
  ext t
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨g⁻¹ • z,?_⟩
    dsimp only
    rw [← conjugate_move g a,← conjugate_move g b,smul_inv_smul]
  rintro ⟨z,rfl⟩
  exact ⟨g • z,by dsimp only; rw [conjugate_move,conjugate_move]⟩

theorem Bridge.image (h : Y.Bridge u a b x y l r) (g : Y.G) :
    Y.Bridge u (MulAut.conj g a) (MulAut.conj g b) (g • x) (g • y) (g • l) (g • r) := by
  refine ⟨torsion_conj (Y := Y) h.left (isConj_iff.mpr ⟨g,rfl⟩),
    torsion_conj (Y := Y) h.right (isConj_iff.mpr ⟨g,rfl⟩),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [conjugate_energy]; exact h.energy
  · rw [conjugate_energy,Y.iso]; exact h.near
  · rw [conjugate_move]; exact h.start
  · rw [conjugate_move]; exact h.stop
  · rw [Y.iso,Y.iso]; exact h.xl
  · rw [Y.iso,Y.iso]; exact h.ly
  · rw [Y.iso,Y.iso]; exact h.xr
  rw [Y.iso,Y.iso]; exact h.ry

theorem test_image (g : Y.G) (l r : Y.X) (B : ℝ) :
    (Y.testGroup l r B).map (MulAut.conj g).toMonoidHom = Y.testGroup (g • l) (g • r) B := by
  unfold testGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext w
  obtain ⟨v,rfl⟩ := (MulAut.conj g).surjective w
  have c : IsConj v (MulAut.conj g v) := isConj_iff.mpr ⟨g,rfl⟩
  simp only [Set.mem_image,Set.mem_ofPred_eq,MulEquiv.coe_toMonoidHom,
    (MulAut.conj g).injective.eq_iff,exists_eq_right,Moves,conjugate_move]
  exact and_congr (Iff.intro (fun f => torsion_conj (Y := Y) f c)
    (fun f => torsion_conj (Y := Y) f c.symm)) Iff.rfl

theorem prefix_image {G : Type} [Group G] (f : G ≃* G) (H : Subgroup G)
    (a b : G) (n : ℕ) :
    (prefixTest H a b n).map f.toMonoidHom =
    prefixTest (H.map f.toMonoidHom) (f a) (f b) n := by
  have iff (v : G) : f v ∈ H.map f.toMonoidHom ↔ v ∈ H :=
    ⟨by rintro ⟨w,m,e⟩; exact (f.injective e) ▸ m,fun h => ⟨_,h,rfl⟩⟩
  have mem (v : G) : f v ∈ prefixTest (H.map f.toMonoidHom) (f a) (f b) n ↔
      v ∈ prefixTest H a b n := by
    induction n generalizing v with
    | zero =>
      simp only [prefixTest,mem_inf,mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,
        inv_inv,← map_inv,← map_mul,iff]
    | succ n ih =>
      have e := map_W f.toMonoidHom a b (n+1)
      change f _ = W (f a) (f b) (n+1) at e
      rw [test_succ,test_succ,ih,← e]
      unfold right
      rw [← map_inv,← map_mul,← map_mul,ih]
  ext w
  obtain ⟨v,rfl⟩ := f.surjective w
  rw [mem]
  exact ⟨by rintro ⟨t,m,e⟩; exact (f.injective e) ▸ m,fun h => ⟨_,h,rfl⟩⟩

theorem pairs_invariant (E) (he : E ∈ Y.pairsAt u) (g : Y.G) :
    E.map (MulAut.conj g).toMonoidHom ∈ Y.pairsAt u := by
  obtain ⟨a,b,x,y,l,r,h,le,rfl⟩ := he
  refine ⟨_,_,_,_,_,_,h.image g,by rw [conjugate_energy]; exact le,?_⟩
  rw [pairGroup,Subgroup.map_sup,pairSpan_map,edgeKernel,prefix_image,test_image]
  rfl

theorem Bridge.range_eq (h : Y.Bridge u a b x y l r) (geo : Geometry Y)
    (ret : Y.PairData u σ) (e : Y.PairEmbedding σ (Y.edgeKernel u a b l r)
      (h.poles geo ret).f a (W a b (m u-1))) :
    e.i.range = Y.pairGroup u a b l r := by
  rw [pairGroup,← h.pole_range geo ret]
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨z,rfl⟩
    rw [e.formula]
    have m : Y.edgeKernel u a b l r ≤ Y.edgeKernel u a b l r ⊔ (h.poles geo ret).f.range :=
      le_sup_left
    have n : (h.poles geo ret).f.range ≤ Y.edgeKernel u a b l r ⊔ (h.poles geo ret).f.range :=
      le_sup_right
    exact mul_mem (m z.left.property) (n ⟨_,rfl⟩)
  · intro k hk
    refine ⟨⟨⟨k,hk⟩,1⟩,?_⟩
    rw [e.formula]
    change k * (h.poles geo ret).f 1 = k
    rw [map_one,mul_one]
  rintro _ ⟨z,rfl⟩
  exact ⟨⟨1,z⟩,by rw [e.formula]; exact one_mul _⟩

end Engel.Stage
