module

public import Engel.InfiniteDepth
public import Mathlib.Algebra.Lie.BaseChange

@[expose] public section

namespace Engel.Local
open TensorProduct Quadratic

variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  (𝕜 : Type) [Field 𝕜] [Algebra (ZMod p) 𝕜]

def embed : L →ₗ⁅ZMod p⁆ (𝕜 ⊗[ZMod p] L) :=
  { TensorProduct.mk (ZMod p) 𝕜 L 1 with
    map_lie' := by
      intro x y
      change (1 : 𝕜) ⊗ₜ[ZMod p] ⁅x,y⁆ = ⁅(1 : 𝕜) ⊗ₜ[ZMod p] x,(1 : 𝕜) ⊗ₜ[ZMod p] y⁆
      rw [LieAlgebra.ExtendScalars.bracket_tmul,one_mul] }

theorem interpolate {V : Type} [LieRing V] [LieAlgebra 𝕜 V] (x y z : V)
    (nil : ∀ r : ZMod p,
      (fun v => ⁅x + algebraMap (ZMod p) 𝕜 r • y,v⁆)^[p-1] z = 0) (t : 𝕜) :
    (fun v => ⁅x + t • y,v⁆)^[p-1] z = 0 := by
  classical
  let F := Finset.univ.image (algebraMap (ZMod p) 𝕜)
  have size : F.card = p := by
    unfold F
    rw [Finset.card_image_iff.mpr (algebraMap (ZMod p) 𝕜).injective.injOn,
      Finset.card_univ,ZMod.card]
  have d : Degree 1 (fun c : 𝕜 => x + c • y) :=
    (Degree.const 1 _).add (Degree.const 0 y).times
  apply (d.iterated z (p-1)).vanish F (by have hp : p.Prime := Fact.out; have := hp.pos; omega)
  intro a ha
  obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp ha
  exact nil r

theorem base_change (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0)
    (X Y : 𝕜 ⊗[ZMod p] L) : (fun v => ⁅X,v⁆)^[p-1] Y = 0 := by
  have pure (x : L) : (fun v => ⁅embed (p := p) 𝕜 x,v⁆)^[p-1] Y = 0 := by
    let D := Thin.left p (embed (p := p) 𝕜 x)
    have scalar (t : 𝕜) (y : 𝕜 ⊗[ZMod p] L) (n) : (D^n) (t • y) = t • (D^n) y := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,ih,Module.End.mul_apply]
        exact lie_smul t (embed (p := p) 𝕜 x) ((D^n) y)
    rw [← Thin.left_pow (p := p)]
    induction Y using TensorProduct.inductionOn with
    | add a b h k => rw [map_add,h,k,add_zero]
    | tmul t y =>
      have e : t ⊗ₜ[ZMod p] y = t • embed (p := p) 𝕜 y := by
        change _ = t • ((1 : 𝕜) ⊗ₜ[ZMod p] y)
        rw [smul_tmul',smul_eq_mul,mul_one]
      have u : (D^(p-1)) (embed (p := p) 𝕜 y) = 0 := by
        rw [show D = Thin.left p (embed (p := p) 𝕜 x) from rfl,Thin.left_pow,← map_iterate,nil,map_zero]
      rw [e]
      exact (scalar t (embed (p := p) 𝕜 y) (p-1)).trans (by rw [u,smul_zero])
  let P (a : 𝕜 ⊗[ZMod p] L) :=
    ∀ b : L, (fun v => ⁅a+embed (p := p) 𝕜 b,v⁆)^[p-1] Y = 0
  have extend (u : 𝕜 ⊗[ZMod p] L) (a) (ha : P a) : P (a + u) := by
    induction u using TensorProduct.inductionOn generalizing a with
    | add u v h k => rw [← add_assoc]; exact k _ (h _ ha)
    | tmul t x =>
      intro b
      have e (r : ZMod p) : (a + embed (p := p) 𝕜 b) + algebraMap (ZMod p) 𝕜 r • embed (p := p) 𝕜 x =
          a + embed (p := p) 𝕜 (b + r • x) := by
        rw [map_add,map_smul,add_assoc]
        congr 2
        change _ • ((1 : 𝕜) ⊗ₜ[ZMod p] x) = r • ((1 : 𝕜) ⊗ₜ[ZMod p] x)
        rw [smul_tmul',smul_tmul',Algebra.smul_def r,smul_eq_mul]
      have eq : t ⊗ₜ[ZMod p] x = t • embed (p := p) 𝕜 x := by
        change _ = t • ((1 : 𝕜) ⊗ₜ[ZMod p] x)
        rw [smul_tmul',smul_eq_mul,mul_one]
      rw [add_right_comm,eq]
      exact interpolate (p := p) 𝕜 _ _ _ (fun r => by rw [e]; exact ha _) t
  have h := extend X 0 (fun y => by rw [zero_add]; exact pure y) 0
  rwa [zero_add,map_zero,add_zero] at h

end Engel.Local
