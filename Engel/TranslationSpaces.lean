module

public import Engel.FixedVectors

@[expose] public section

namespace Engel.Graded
open Action

def translate (p : ℕ) (G : Type) [Group G] :
    G →* Module.End (ZMod p) (G → ZMod p) where
  toFun g :=
    { toFun f x := f (x*g)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    funext x
    exact congrArg f (mul_one x)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    funext x
    exact congrArg f (mul_assoc x g h).symm

variable {p : ℕ} {G H : Type} [Group G] [Group H]

theorem pullback (q : G →* H) (onto : Function.Surjective q) (f : H → ZMod p) (n) :
    f ∘ q ∈ space (translate p G) n ↔ f ∈ space (translate p H) n := by
  induction n generalizing f with
  | zero =>
    simp only [space,Submodule.mem_bot]
    exact ⟨fun e => funext (fun y => by obtain ⟨x,rfl⟩ := onto y; exact congrFun e x),
      fun e => by rw [e]; rfl⟩
  | succ n ih =>
    rw [succ,succ]
    have step (x : G) : translate p G x (f ∘ q) - f ∘ q =
        (translate p H (q x) f - f) ∘ q := by
      funext y
      change f (q (y*x)) - _ = f (q y * q x) - _
      rw [map_mul]
      rfl
    constructor
    · intro h z
      obtain ⟨x,rfl⟩ := onto z
      exact (ih _).mp (by rw [← step]; exact h x)
    intro h x
    rw [step,ih]
    exact h _

theorem constant {a : Bool → G} (gen : Subgroup.closure (Set.range a) = ⊤)
    {f : G → ZMod p} (h : ∀ i, translate p G (a i) f = f) (x) : f x = f 1 := by
  have e := Action.generators (translate p G) gen 0 f
    (fun i => by rw [h,sub_self]; exact zero_mem _) x
  rw [space,Submodule.mem_bot,sub_eq_zero] at e
  have t : f (1*x) = f 1 := congrFun e 1
  rwa [one_mul] at t

theorem finite_space (p) [Fact (Nat.Prime p)]
    {a : Bool → G} (gen : Subgroup.closure (Set.range a) = ⊤) (n) :
    Finite (space (translate p G) n) := by
  let R := translate p G
  induction n with
  | zero =>
    have : Subsingleton (space R 0) := by
      constructor
      intro x y
      exact Subtype.ext ((show x.val = 0 from x.property).trans
        (show y.val = 0 from y.property).symm)
    exact Finite.of_injective (fun _ => ()) (fun _ _ _ => this.elim _ _)
  | succ n ih =>
    let data (f : space R (n+1)) : ZMod p × (Bool → space R n) :=
      (f.val 1,fun i => ⟨R (a i) f.val - f.val, (succ R _ _).mp f.property _⟩)
    apply Finite.of_injective data
    intro f g eq
    have h (i) : R (a i) (f.val - g.val) = f.val - g.val := by
      have e : R (a i) f.val - f.val = R (a i) g.val - g.val :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd eq) i)
      rw [map_sub]
      calc
        _ = (R (a i) f.val - f.val) - (R (a i) g.val - g.val) + (f.val - g.val) := by abel
        _ = _ := by rw [e,sub_self,zero_add]
    apply Subtype.ext
    funext x
    apply sub_eq_zero.mp
    exact (constant gen h x).trans (sub_eq_zero.mpr (congrArg Prod.fst eq))

end Engel.Graded
