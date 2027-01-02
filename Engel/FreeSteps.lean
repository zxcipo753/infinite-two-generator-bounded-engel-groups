module

public import Engel.Alternating
public import Engel.Action
public import Engel.Section
public import Engel.InfiniteOrder

@[expose] public section

namespace Engel.Factors
variable {G : Type} [Group G]

def intFactor (g : G) : Multiplicative ℤ →* G where
  toFun a := g ^ a.toAdd
  map_one' := zpow_zero _
  map_mul' x y := zpow_add g x.toAdd y.toAdd

def intEval (g : Bool → G) : Star (Multiplicative ℤ) →* G :=
  Monoid.CoprodI.lift (M := fun _ : Bool => Multiplicative ℤ) (fun b => intFactor (g b))

theorem intEval_inc (g : Bool → G) (b) (a : Multiplicative ℤ) :
    intEval g (inc b a) = g b ^ a.toAdd :=
  Monoid.CoprodI.lift_of (M := fun _ : Bool => Multiplicative ℤ)
    (fun i => intFactor (g i)) (i := b) a

def splitLetters : Words →* Star (Multiplicative ℤ) :=
  FreeGroup.lift fun b => inc b (Multiplicative.ofAdd 1)

theorem intEval_split (g : Bool → G) :
    (intEval g).comp splitLetters = FreeGroup.lift g := by
  apply FreeGroup.ext_hom
  intro b
  rw [MonoidHom.comp_apply,splitLetters,FreeGroup.lift_apply_of,intEval_inc,
    toAdd_ofAdd,zpow_one,FreeGroup.lift_apply_of]

theorem splitLetters_injective : Function.Injective splitLetters := by
  have left : (intEval (FreeGroup.of : Bool → Words)).comp splitLetters = MonoidHom.id _ := by
    rw [intEval_split]
    exact FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of
  intro a b h
  exact (DFunLike.congr_fun left a).symm.trans
    ((congrArg (intEval FreeGroup.of) h).trans (DFunLike.congr_fun left b))

end Engel.Factors

namespace Engel.Stage
open Factors
variable {Y : Stage} {D q : ℝ}

/-- The first syllable already prevents a closed path. This also works
for a single syllable and makes no cyclic reduction assumption. -/
theorem no_closed_steps (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (x : Y.X) (f : ℕ → Y.G) (k : ℕ) (hk : 0 < k)
    (step : ∀ i < k, 2*q + 4*D < Y.disp (f i) x)
    (turn : ∀ i, i+2 ≤ k → gp ((f i)⁻¹ • x) (f (i+1) • x) x ≤ q) :
    partialProd f k • x ≠ x := by
  let z := fun n => partialProd f n • x
  have dist_step (i) : dist (z i) (z (i+1)) = Y.disp (f i) x := by
    unfold z
    rw [partialProd,mul_smul,Y.iso]
    rfl
  have br : Broken z k q D := by
    refine ⟨hd,hq,hyp,?_,fun i _ h => (step i (by omega)).trans_eq (dist_step i).symm⟩
    intro i hi
    have p := turn i hi
    rw [← gp_iso (partialProd f (i+1))] at p
    have first : partialProd f (i+1) • (f i)⁻¹ • x = z i := by
      rw [partialProd,mul_smul,smul_inv_smul]
    rw [first,← mul_smul] at p
    exact p
  intro eq
  have h := br.vertex (i := 0) (j := 1) (l := k) (by decide) hk le_rfl
  have e : z k = z 0 := by simpa [z,partialProd] using eq
  rw [e,gp,dist_self,dist_comm (z 1) (z 0),dist_step] at h
  linarith [step 0 hk]

/-- All nonzero signed powers are allowed as syllables. The products
are only required between different factors at the same point. -/
theorem free_steps (hyp : Hyperbolic Y.X D) (hd : 0 ≤ D) (hq : 0 ≤ q)
    (x : Y.X) (g : Bool → Y.G)
    (step : ∀ b (i : ℤ), i ≠ 0 → 2*q + 4*D < Y.disp (g b ^ i) x)
    (turn : ∀ b (i j : ℤ), gp (g b ^ i • x) (g (!b) ^ j • x) x ≤ q) :
    Function.Injective (FreeGroup.lift g) := by
  have nonzero (w : Factors.Star (Multiplicative ℤ)) (ne : w ≠ 1) : intEval g w ≠ 1 := by
    obtain ⟨b,_,_,a,ha,prod⟩ := spelling w ne
    let f := fun i => g (side b i) ^ (a i).toAdd
    have map (n) : intEval g (partialProd (fun i => inc (side b i) (a i)) n) =
        partialProd f n := by
      induction n with
      | zero => exact map_one _
      | succ n ih => rw [partialProd,map_mul,ih,intEval_inc]; rfl
    have pos : 0 < len w := Nat.pos_of_ne_zero (fun e => ne (len_zero e))
    have h := no_closed_steps hyp hd hq x f (len w) pos
      (fun i hi => step _ _ (fun e => ha i hi (Multiplicative.toAdd.injective e)))
      (fun i _ => by
        unfold f
        rw [side_next,← zpow_neg]
        exact turn _ _ _)
    intro eq
    rw [← map,prod,eq,one_smul] at h
    exact h rfl
  rw [← intEval_split]
  intro a b e
  apply splitLetters_injective
  apply mul_inv_eq_one.mp
  by_contra h
  apply nonzero _ h
  rw [map_mul,map_inv,mul_inv_eq_one]
  exact e

end Engel.Stage
