module

public import Engel.SparseLamps

@[expose] public section

namespace Engel.Lamps
open NC Factors
variable {C : Type} [Group C] {s : Size}

def wire (x y z : C) (i : ℕ) : C :=
  if i = 1 then x⁻¹ else if i = 4 then y⁻¹ else if i = 10 then z else 1

def plug (s : Size) (x y z : C) (i : ZMod s.p) : C :=
  wire x y z i.val * (wire x y z (i+1).val)⁻¹

theorem connect (big : 21 < s.p) (x y z : C) :
    plug s x y z 0 = x ∧ plug s x y z 3 = y ∧ plug s x y z 10 = z := by
  have val (n : ℕ) (h : n ≤ 11) : (n : ZMod s.p).val = n :=
    ZMod.val_natCast_of_lt (by omega)
  have h3 : (3 : ZMod s.p).val = 3 := by simpa using val 3 (by decide)
  have h4 : (3+1 : ZMod s.p).val = 4 := by convert val 4 (by decide) using 2; norm_num
  have h10 : (10 : ZMod s.p).val = 10 := by simpa using val 10 (by decide)
  have h11 : (10+1 : ZMod s.p).val = 11 := by convert val 11 (by decide) using 2; norm_num
  simp [plug,ZMod.val_one,h3,h4,h10,h11,wire]

theorem plug_bound (x y z : C) (i : ZMod s.p) (h : 10 < i.val) : plug s x y z i = 1 := by
  have : (i+1).val = 0 ∨ (i+1).val = i.val + 1 := by
    rw [ZMod.val_add,ZMod.val_one]
    have := ZMod.val_lt i
    rcases lt_or_eq_of_le (show i.val + 1 ≤ s.p by omega) with lt|eq
    · exact Or.inr (Nat.mod_eq_of_lt lt)
    exact Or.inl (by rw [eq,Nat.mod_self])
  unfold plug wire
  split_ifs <;> first | omega | simp

theorem separate (big : 21 < s.p) (x y z : C) (i : ZMod s.p) (ne : i ≠ 0) :
    plug s x y z i = 1 ∨ plug s x y z (i+10) = 1 := by
  by_cases h : 10 < i.val
  · exact Or.inl (plug_bound x y z i h)
  right
  apply plug_bound
  have h10 : (10 : ZMod s.p).val = 10 := by
    simpa using (ZMod.val_natCast_of_lt (n := s.p) (a := 10) (by omega))
  have : i.val ≠ 0 := by simpa using ne
  rw [ZMod.val_add,h10,Nat.mod_eq_of_lt (by omega)]
  omega

def rail (s : Size) (C : Type) [Group C] : Cp s →* Wr C (ZMod s.p) where
  toFun j := slide C j.toAdd
  map_one' := slide_zero
  map_mul' _ _ := slide_add _ _

def circuit (s : Size) (x y z : C) : PairFree s →* Wr C (ZMod s.p) :=
  let b := lamp (fun i : ZMod s.p => wire x y z i.val)
  Monoid.CoprodI.lift (M := fun _ : Bool => Cp s)
    (fun j => if j then (MulAut.conj b).toMonoidHom.comp (rail s C) else rail s C)

def tap (s : Size) (i : ZMod s.p) : PairFree s :=
  let t := inc false (Multiplicative.ofAdd i)
  t * (inc true (.ofAdd 1) * (inc false (.ofAdd 1))⁻¹) * t⁻¹

theorem tap_eval (x y z : C) (i : ZMod s.p) :
    circuit s x y z (tap s i) = lamp (fun j => plug s x y z (j+i)) := by
  have a (k : ZMod s.p) : circuit s x y z (inc false (.ofAdd k)) = slide C k :=
    Monoid.CoprodI.lift_of (M := fun _ : Bool => Cp s) _ _
  let f := fun j : ZMod s.p => wire x y z j.val
  have b : circuit s x y z (inc true (.ofAdd 1)) =
      lamp f * slide C (1 : ZMod s.p) * (lamp f)⁻¹ :=
    Monoid.CoprodI.lift_of (M := fun _ : Bool => Cp s) _ _
  have u : lamp f * slide C (1 : ZMod s.p) * (lamp f)⁻¹ * (slide C 1)⁻¹ =
      lamp (plug s x y z) := by
    rw [mul_assoc (lamp f * _),mul_assoc,← mul_assoc (slide C 1),← map_inv,shifted,← map_mul]
    rfl
  unfold tap
  simp only [map_mul,map_inv,a,b,u,shifted]

end Engel.Lamps
