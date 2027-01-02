module

public import Engel.PairSpectrum

@[expose] public section

namespace Engel.Stage
open Subgroup Factors NC SemidirectProduct Bounds
variable {Y : Stage} {u : ℕ} {a b : Y.G} {x y l r : Y.X} {σ : Size}

/-- Realization of the pair input, before identifying its hull
stabilizer. The projection to the free product is retained explicitly. -/
structure PairEmbedding (Y : Stage) (σ : Size) (K : Subgroup Y.G)
    (f : PairFree σ →* Y.G) (a w : Y.G) where
  α : Cp σ →* MulAut K
  i : PairE σ α →* Y.G
  injective : Function.Injective i
  formula : ∀ v, i v = v.left.val * f v.right
  norm : a ∈ normalizer (K : Set Y.G)
  action : ∀ t : K, (α (.ofAdd 1) t).val = a*t.val*a⁻¹
  left : i (inr (inc false (.ofAdd 1))) = a
  second : i (inr (inc true (.ofAdd 1))) = w*a*w⁻¹
  conjugator : ∀ t : K, w⁻¹*i (inl t)*w = a⁻¹*i (inl t)*a

namespace PairEmbedding
variable {K : Subgroup Y.G} {f : PairFree σ →* Y.G} {w : Y.G}
    (e : Y.PairEmbedding σ K f a w)
include e

theorem extension [Finite K] (norm : f.range ≤ normalizer (K : Set Y.G)) :
    Y.finiteExtension f.range e.i.range := by
  refine ⟨?_,K,inferInstance,norm,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨⟨1,z⟩,by rw [e.formula]; exact one_mul _⟩
  rintro _ ⟨v,rfl⟩
  exact ⟨_,v.left.property,_,⟨v.right,rfl⟩,e.formula v⟩

theorem kernel_pullback :
    ((pairMap σ e.α).ker.map e.i).comap e.i = (pairMap σ e.α).ker := by
  ext z
  constructor
  · rintro ⟨v,hv,eq⟩
    exact e.injective eq ▸ hv
  intro h
  exact ⟨z,h,rfl⟩

theorem difference (v : PairE σ e.α) : e.i v * (f v.right)⁻¹ ∈ K := by
  rw [e.formula,mul_inv_cancel_right]; exact v.left.property

end PairEmbedding

namespace Bridge
variable (h : Y.Bridge u a b x y l r) (geo : Geometry Y) (ret : Y.PairData u σ)
include h geo ret

theorem presentation (cls : σ.c = c u) :
    Nonempty (Y.PairEmbedding σ (Y.edgeKernel u a b l r) (h.poles geo ret).f
      a (W a b (m u-1))) := by
  have := h.finite geo ret
  have := h.kernel_finite geo ret
  let K := Y.edgeKernel u a b l r
  let f := (h.poles geo ret).f
  have data : a ∈ normalizer (K : Set Y.G) ∧
      Y.pairSpan (m u) a b ≤ normalizer (K : Set Y.G) ∧
      (∀ t ∈ K, Engel.right t (W a b (m u-1)) = Engel.right t a) ∧
      (∀ t ∈ K, W a b (m u)*t*(W a b (m u))⁻¹ = a*t*a⁻¹) := by
    unfold K edgeKernel
    exact kernel_actions ret.history (Y.testGroup l r (10^15)) a b (m u)
      (by rw [cls]; unfold m; omega)
  have na := data.1
  obtain ⟨α,act⟩ := action_of_normalizer na (h.left_order geo ret)
  have gen : f (inc false (.ofAdd 1)) = a ∧ f (inc true (.ofAdd 1)) = W a b (m u) := by
    rw [longWord]
    exact poleMap_generators (h.left_order geo ret) (W a b (m u-1))
  have both (j : Bool) (t : K) : (α (.ofAdd 1) t).val =
      f (inc j (.ofAdd 1)) * t.val * (f (inc j (.ofAdd 1)))⁻¹ := by
    cases j
    · rw [gen.1,act]
    rw [gen.2,act]
    exact (data.2.2.2 _ t.property).symm
  obtain ⟨i,inj,form⟩ := semidirect_map f α both
    ((h.poles geo ret).disjoint (h.normalizes geo ret cls))
  have right_eq (v : PairFree σ) : i (inr v) = f v := by rw [form]; exact one_mul _
  have left_eq (t : K) : i (inl t) = t.val := by
    rw [form]; change t.val * f 1 = _; rw [map_one,mul_one]
  refine ⟨⟨α,i,inj,form,na,act,(right_eq _).trans gen.1,
    (right_eq _).trans (gen.2.trans (longWord _ _ _)),?_⟩⟩
  intro t
  rw [left_eq]
  exact data.2.2.1 _ t.property

theorem candidate (cls : σ.c = c u) :
    ∃ e : Y.PairEmbedding σ (Y.edgeKernel u a b l r) (h.poles geo ret).f a (W a b (m u-1)),
      Y.finiteExtension (Y.pairSpan (m u) a b) e.i.range ∧
      (L u:ℝ) < Y.systole e.i.range ∧ 2*(nominal u x y-pairError u) ≤ Y.systole e.i.range ∧
      Y.systole e.i.range ≤ 2*(nominal u x y+pairError u) := by
  have := h.kernel_finite geo ret
  obtain ⟨e⟩ := h.presentation geo ret cls
  have ext := e.extension (h.normalizes geo ret cls)
  rw [h.pole_range geo ret] at ext
  exact ⟨e,ext,h.pair_systole geo ret ext⟩

end Bridge
end Engel.Stage
