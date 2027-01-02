module

public import Engel.PrimeLie
public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

namespace Engel.Graded
namespace Action
variable {p : ℕ} {V G : Type} [AddCommGroup V] [Module (ZMod p) V] [Group G]
  (R : G →* Module.End (ZMod p) V)

/-- Increasing filtration by kernels of products of differences. -/
def space : ℕ → Submodule (ZMod p) V
  | 0 => ⊥
  | n+1 => ⨅ g, (space n).comap (R g - 1)

theorem succ (n : ℕ) (v : V) :
    v ∈ space R (n+1) ↔ ∀ g, R g v - v ∈ space R n := by
  rw [space,Submodule.mem_iInf]
  rfl

theorem inclusion (n : ℕ) : space R n ≤ space R (n+1) := by
  induction n with
  | zero => rw [space]; exact bot_le
  | succ n ih =>
    intro v h
    exact (succ R _ _).mpr fun g => ih ((succ R _ _).mp h g)

theorem invariant (n) {v : V} (h : v ∈ space R n) (g) : R g v ∈ space R n := by
  have t := (succ R n v).mp (inclusion R n h) g
  simpa using (space R n).add_mem t h

theorem generators {a : Bool → G} (gen : Subgroup.closure (Set.range a) = ⊤)
    (n) (v : V) (good : ∀ i, R (a i) v - v ∈ space R n) (g) : R g v - v ∈ space R n := by
  have h : g ∈ Subgroup.closure (Set.range a) := by rw [gen]; exact Subgroup.mem_top _
  induction h using Subgroup.closure_induction with
  | mem x e => obtain ⟨i,rfl⟩ := e; exact good i
  | one => simp
  | mul x y _ _ hx hy =>
    have t := (space R n).add_mem (invariant R n hy x) hx
    rw [map_mul,Module.End.mul_apply]
    simpa only [map_sub,sub_add_sub_cancel] using t
  | inv x _ h =>
    have t := (space R n).neg_mem (invariant R n h x⁻¹)
    rw [map_sub,← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,
      Module.End.one_apply,neg_sub] at t
    exact t

abbrev Tower := ∀ n : ℕ, space R n

def shift : Module.End (ZMod p) (Tower R) where
  toFun w
    | 0 => 0
    | n+1 => ⟨w n,inclusion R n (w n).property⟩
  map_add' x y := by funext n; cases n <;> exact Subtype.ext (by simp)
  map_smul' r x := by funext n; cases n <;> exact Subtype.ext (by simp)

theorem shift_injective : Function.Injective (shift R) := by
  intro x y e
  funext n
  have t := congrArg Subtype.val (congrFun e (n+1))
  exact Subtype.ext t

def diagonal : G →* Module.End (ZMod p) (Tower R) where
  toFun g :=
    { toFun w n := ⟨R g (w n),invariant R n (w n).property g⟩
      map_add' x y := funext fun _ => Subtype.ext (map_add _ _ _)
      map_smul' r x := funext fun _ => Subtype.ext (map_smul _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro w
    funext n
    apply Subtype.ext
    exact DFunLike.congr_fun (map_one R) _
  map_mul' g h := by
    apply LinearMap.ext
    intro w
    funext n
    apply Subtype.ext
    exact DFunLike.congr_fun (map_mul R g h) _

def delta (g : G) : Module.End (ZMod p) (Tower R) where
  toFun w n := ⟨R g (w (n+1)) - (w (n+1)).val, (succ R n _).mp (w (n+1)).property g⟩
  map_add' x y := by
    funext n
    apply Subtype.ext
    simp only [Pi.add_apply,Submodule.coe_add,map_add]
    abel
  map_smul' r x := by
    funext n
    apply Subtype.ext
    simp [smul_sub]

theorem factor (g : G) : diagonal R g - 1 = shift R * delta R g := by
  apply LinearMap.ext
  intro w
  funext n
  apply Subtype.ext
  cases n with
  | zero =>
    change R g (w 0) - (w 0).val = 0
    have h : (w 0).val = 0 := (w 0).property
    simp [h]
  | succ n => rfl

theorem commute (g : G) : Commute (shift R) (delta R g) := by
  apply LinearMap.ext
  intro w
  funext n
  apply Subtype.ext
  cases n with
  | zero =>
    change 0 = R g (w 0) - (w 0).val
    have h : (w 0).val = 0 := (w 0).property
    simp [h]
  | succ n => rfl

end Action
end Engel.Graded
