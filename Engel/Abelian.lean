module

public import Engel.Initial

@[expose] public section

namespace Engel
open Filter

variable {k : ℕ}

abbrev Zpair := Multiplicative ℤ × Multiplicative ℤ

def sums : Words →* Zpair :=
  FreeGroup.lift (fun i => if i then (.ofAdd 1,1) else (1,.ofAdd 1))

theorem tail_zero (hk : 0 < k) (q : Words →* Multiplicative ℤ)
    {w : Words} (hw : w ∈ tailKernel k) : q w = 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (show ∀ᶠ p : ℕ in atTop, p.Prime →
    PresentedGroup.mk (rels k p) w = 1 from hw)
  let z := (q w).toAdd
  obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes (max N (z.natAbs+1))
  let red : Multiplicative ℤ →* Multiplicative (ZMod p) :=
    { toFun := fun x => .ofAdd (x.toAdd : ZMod p)
      map_one' := by apply Multiplicative.toAdd.injective; exact Int.cast_zero
      map_mul' := fun _ _ => Multiplicative.toAdd.injective (Int.cast_add _ _) }
  have pw : ∀ x : Multiplicative (ZMod p), x^p = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    simp [nsmul_eq_mul]
  have law : Law k (Multiplicative (ZMod p)) := by
    intro x y
    exact e_persist (i := 1) (by simp [e,mul_comm]) hk
  obtain ⟨f,hf⟩ := descend (red.comp q) pw law
  have eq := hf w
  rw [hN p (max_le_iff.mp hp).1 pr,map_one] at eq
  have hd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (congrArg Multiplicative.toAdd eq.symm)
  obtain ⟨a,ha⟩ := hd
  apply Multiplicative.toAdd.injective
  change z = 0
  by_contra hn
  have dvd : p ∣ z.natAbs := ⟨a.natAbs,by rw [ha, Int.natAbs_mul, Int.natAbs_natCast]⟩
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) dvd)) (max_le_iff.mp hp).2

def diagonalCoordinates (hk : 0 < k) : Abelianization (Diagonal k) →* Zpair :=
  Abelianization.lift (QuotientGroup.lift (tailKernel k) sums (by
    intro w hw
    exact Prod.ext (tail_zero hk ((MonoidHom.fst _ _).comp sums) hw)
      (tail_zero hk ((MonoidHom.snd _ _).comp sums) hw)))

def marked (k : ℕ) : Words →* Abelianization (Diagonal k) :=
  Abelianization.of.comp (QuotientGroup.mk' (tailKernel k))

theorem diagonalCoordinates_apply (hk : 0 < k) (w : Words) :
    diagonalCoordinates hk (marked k w) = sums w := rfl

def rebuild (k : ℕ) : Zpair →* Abelianization (Diagonal k) where
  toFun x := marked k (FreeGroup.of true) ^ x.1.toAdd * marked k (FreeGroup.of false) ^ x.2.toAdd
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul,Prod.snd_mul,toAdd_mul,zpow_add]; ac_rfl

theorem abelianization (hk : 0 < k) :
    ∃ e : Abelianization (Diagonal k) ≃* Zpair, ∀ w, e (marked k w) = sums w := by
  have left : ((rebuild k).comp (diagonalCoordinates hk)).comp (marked k) = marked k := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,diagonalCoordinates_apply,sums,FreeGroup.lift_apply_of]
    cases i <;> simp [rebuild]
  have onto : Function.Surjective (marked k) :=
    (QuotientGroup.mk'_surjective (commutator (Diagonal k))).comp (QuotientGroup.mk'_surjective _)
  have l : Function.LeftInverse (rebuild k) (diagonalCoordinates hk) := by
    intro x
    obtain ⟨w,rfl⟩ := onto x
    exact DFunLike.congr_fun left w
  have r : Function.RightInverse (rebuild k) (diagonalCoordinates hk) := by
    rintro ⟨x,y⟩
    simp [rebuild, map_zpow, diagonalCoordinates_apply, sums]
    constructor <;> apply Multiplicative.toAdd.injective <;> simp
  exact ⟨{ toFun := diagonalCoordinates hk, invFun := rebuild k, left_inv := l, right_inv := r,
           map_mul' := map_mul _ },diagonalCoordinates_apply hk⟩

end Engel
