module

public import Engel.DifferenceDegree

@[expose] public section

namespace Engel.Quadratic
variable {𝕜 L : Type} [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
  {f g : 𝕜 → L} {m n : ℕ}

theorem Degree.transfer {V : Type} [AddCommGroup V] [Module 𝕜 V]
    (h : Degree n f) (A : L →ₗ[𝕜] V) : Degree n (fun t => A (f t)) := by
  induction n generalizing f with
  | zero => exact fun s t => congrArg A (h s t)
  | succ n ih =>
    intro s
    obtain ⟨F,u,v⟩ := h s
    refine ⟨_,ih u,fun t => ?_⟩
    dsimp only
    rw [v t,map_add,map_smul]

theorem Degree.lie (hf : Degree m f) (hg : Degree n g) :
    Degree (m+n) (fun t => ⁅f t,g t⁆) := by
  induction m generalizing f with
  | zero =>
    let A : Module.End 𝕜 L :=
      { toFun x := ⁅f 0,x⁆
        map_add' _ _ := lie_add _ _ _
        map_smul' _ _ := lie_smul _ _ _ }
    rw [Nat.zero_add,show f = fun _ => f 0 from funext (hf 0)]
    exact hg.map A
  | succ m ih =>
    rw [Nat.succ_add]
    intro s
    obtain ⟨F,p,e⟩ := hf s
    cases n with
    | zero =>
      refine ⟨_,ih p,fun t => ?_⟩
      dsimp only
      rw [e t,hg s t,add_lie,smul_lie]
    | succ n =>
      obtain ⟨G,q,d⟩ := hg s
      let A : Module.End 𝕜 L :=
        { toFun x := ⁅f s,x⁆
          map_add' _ _ := lie_add _ _ _
          map_smul' _ _ := lie_smul _ _ _ }
      have up : Degree (m+(n+1)) (fun t => A (G t)) := by
        have step {i j} (le : i ≤ j) (h : Degree i (fun t => A (G t))) :
            Degree j (fun t => A (G t)) := by
          induction j,le using Nat.le_induction with
          | base => exact h
          | succ _ _ k => exact k.raise
        exact step (by omega : n ≤ _) (q.map A)
      refine ⟨_,(ih p).add up,fun t => ?_⟩
      change ⁅f t,g t⁆ = ⁅f s,g s⁆ + (t-s) • (⁅F t,g t⁆ + ⁅f s,G t⁆)
      rw [e t,add_lie,smul_lie,d t,lie_add,lie_smul,smul_add]
      abel

theorem Degree.iterated (hf : Degree 1 f) (x : L) (n : ℕ) :
    Degree n (fun t => (fun v => ⁅f t,v⁆)^[n] x) := by
  induction n with
  | zero => exact Degree.const _ _
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    rw [Nat.add_comm n]
    exact hf.lie ih

end Engel.Quadratic
