module

public import Engel.DifferenceSpaces

@[expose] public section

namespace Engel.Graded.Action
variable {p : ℕ} {V G : Type} [AddCommGroup V] [Module (ZMod p) V] [Group G]
  (R : G →* Module.End (ZMod p) V)

abbrev Sheet := Tower R ⧸ LinearMap.range (shift R)
abbrev projection : Tower R →ₗ[ZMod p] Sheet R := (LinearMap.range (shift R)).mkQ

theorem zero_iff (w) : projection R w = 0 ↔ ∃ v, shift R v = w :=
  Submodule.Quotient.mk_eq_zero _

theorem shift_zero (w) : projection R (shift R w) = 0 :=
  (zero_iff R _).mpr ⟨w,rfl⟩

def letter (g : G) : Module.End (ZMod p) (Sheet R) :=
  (LinearMap.range (shift R)).mapQ _ (delta R g) (by
    rintro _ ⟨w,rfl⟩
    exact ⟨_,DFunLike.congr_fun (commute R g).eq w⟩)

theorem letter_apply (g) (w) : letter R g (projection R w) = projection R (delta R g w) := rfl

def filtered : System G (Module.End (ZMod p) (Tower R)) (Module.End (ZMod p) (Sheet R)) where
  ρ := diagonal R
  t := shift R
  regular := by
    intro x y e
    exact LinearMap.ext fun w => shift_injective R (DFunLike.congr_fun e w)
  central g := by
    have h := factor R g
    have e : diagonal R g = shift R * delta R g + 1 := sub_eq_iff_eq_add.mp h
    rw [e]
    exact ((Commute.refl _).mul_right (commute R g)).add_right (Commute.one_right _)
  red x y := ∀ w, projection R (x w) = y (projection R w)
  zero := by intro w; simp
  one := fun w => rfl
  param := shift_zero R
  trivial g w := by
    rw [sub_eq_iff_eq_add.mp (factor R g),LinearMap.add_apply,Module.End.mul_apply,map_add,
      shift_zero,zero_add]
    rfl
  add h k w := by rw [LinearMap.add_apply,map_add,h,k,LinearMap.add_apply]
  sub h k w := by rw [LinearMap.sub_apply,map_sub,h,k,LinearMap.sub_apply]
  mul h k w := by rw [Module.End.mul_apply,h,k,Module.End.mul_apply]
  unique := by
    intro x h
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (LinearMap.range (shift R)).mkQ_surjective v
    exact (h w).symm.trans (map_zero _)

theorem letter_atom (g) : letter R g ∈ (filtered R).atoms := by
  refine ⟨g,1,delta R g,Nat.one_pos,?_,commute R g,fun _ => rfl⟩
  rw [pow_one]
  exact factor R g

theorem stop_drops {a : Bool → G} (gen : Subgroup.closure (Set.range a) = ⊤)
    {b : Module.End (ZMod p) (Sheet R)} {n} (stop : Stops (letter R ∘ a) n b)
    (w u : Tower R) (e : projection R w = b (projection R u)) :
    (w (n+1)).val ∈ space R n := by
  induction n generalizing b w with
  | zero =>
    rw [Stops] at stop
    rw [stop,LinearMap.zero_apply] at e
    obtain ⟨v,rfl⟩ := (zero_iff R _).mp e
    exact (v 0).property
  | succ n ih =>
    apply (succ R _ _).mpr
    apply generators R gen
    intro i
    exact ih (stop i) (delta R (a i) w) (by
      rw [← letter_apply,e]
      rfl)

theorem stabilization [Fact p.Prime] (pow : ∀ g : G, g^p = 1) (lie : PrimeLie p)
    {a : Bool → G} (gen : Subgroup.closure (Set.range a) = ⊤) :
    ∃ n, space R (n+1) ≤ space R n := by
  classical
  have put (n) (v : space R n) : ∃ w : Tower R, w n = v :=
    ⟨Function.update 0 n v,Function.update_self ..⟩
  cases subsingleton_or_nontrivial (Tower R) with
  | inl h =>
    refine ⟨0,fun v hv => ?_⟩
    obtain ⟨w,e⟩ := put 1 ⟨v,hv⟩
    rw [h.elim w 0] at e
    exact (congrArg Subtype.val e).symm
  | inr h =>
    let : CharP (Module.End (ZMod p) (Tower R)) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    obtain ⟨n,t⟩ := (filtered R).stop p pow lie (letter R ∘ a) (fun i => letter_atom R _)
    refine ⟨n,fun v hv => ?_⟩
    obtain ⟨w,e⟩ := put (n+1) ⟨v,hv⟩
    have m := stop_drops R gen t w w rfl
    rwa [e] at m

end Engel.Graded.Action
