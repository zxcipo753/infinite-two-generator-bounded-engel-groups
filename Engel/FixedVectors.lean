module

public import Engel.GradedAction
public import Mathlib.GroupTheory.PGroup

@[expose] public section

namespace Engel.Graded.Action
variable {p : ℕ} {V G : Type} [AddCommGroup V] [Module (ZMod p) V] [Group G]
  (R : G →* Module.End (ZMod p) V)

def quotient (n) : G →* Module.End (ZMod p) (V ⧸ space R n) where
  toFun g := (space R n).mapQ _ (R g) (fun _ h => invariant R n h g)
  map_one' := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (space R n).mkQ_surjective v
    exact congrArg (space R n).mkQ (DFunLike.congr_fun (map_one R) w)
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := (space R n).mkQ_surjective v
    exact congrArg (space R n).mkQ (DFunLike.congr_fun (map_mul R g h) w)

theorem exhaustion [Fact p.Prime] [Finite V] (pow : ∀ g : G, g^p = 1)
    {n} (fixed : space R (n+1) ≤ space R n) (v : V) : v ∈ space R n := by
  let N := space R n
  let Q := V ⧸ N
  have : Finite Q := Finite.of_surjective _ N.mkQ_surjective
  by_contra outside
  have nz : N.mkQ v ≠ 0 := mt (Submodule.Quotient.mk_eq_zero N).mp outside
  have order : addOrderOf (N.mkQ v) = p := addOrderOf_eq_prime (by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]) nz
  have dvd : p ∣ Nat.card Q := order ▸ addOrderOf_dvd_natCard (N.mkQ v)
  have pg : IsPGroup p G := fun g => ⟨1,by rw [pow_one,pow]⟩
  let : MulAction G Q := MulAction.compHom _ (quotient R n)
  have z : (0 : Q) ∈ MulAction.fixedPoints G Q := fun g => map_zero (quotient R n g)
  obtain ⟨u,hu,ne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point Q dvd z
  obtain ⟨w,rfl⟩ := N.mkQ_surjective u
  apply ne
  symm
  apply (Submodule.Quotient.mk_eq_zero N).mpr
  apply fixed
  apply (succ R _ _).mpr
  intro g
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change N.mkQ (R g w - w) = 0
  rw [map_sub]
  exact sub_eq_zero.mpr (hu g)

end Engel.Graded.Action
