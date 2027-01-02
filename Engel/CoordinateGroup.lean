module

public import Engel.Truncated
public import Engel.Letters

@[expose] public section

namespace Engel.NC
open Subgroup

structure Size where
  c : ℕ
  p : ℕ
  two : 2 ≤ c
  prime : p.Prime
  bound : c < p

variable (s : Size)

abbrev Alg (s : Size) := Poly s.c s.p

def X (b : Bool) : Alg s := cut s.c (mono [b])

theorem letter_deep (b : Bool) : Deep 1 (X s b) := by
  intro w hw
  have e : w = [] := List.length_eq_zero_iff.mp (by omega)
  rw [e,X,read_cut _ _ (Nat.zero_le _)]
  simp [mono]

theorem letter_pow (b : Bool) : (1 + X s b)^s.p = 1 :=
  unipotent s.prime s.bound (letter_deep s b)

def letter (b : Bool) : (Alg s)ˣ where
  val := 1 + X s b
  inv := (1 + X s b)^(s.p-1)
  val_inv := by rw [← pow_succ', Nat.sub_add_cancel s.prime.pos,letter_pow]
  inv_val := by rw [← pow_succ,Nat.sub_add_cancel s.prime.pos,letter_pow]

abbrev U (s : Size) := spanMarks (letter s)

def gen (b : Bool) : U s := mark (letter s) b

def ev : U s →* Alg s := (Units.coeHom _).comp (U s).subtype

theorem ev_inj : Function.Injective (ev s) := fun _ _ h => Subtype.ext (Units.ext h)

theorem ev_gen (b : Bool) : ev s (gen s b) = 1 + X s b := rfl

theorem gen_power (b : Bool) : gen s b ^ s.p = 1 := by
  apply ev_inj
  rw [map_pow,ev_gen,letter_pow,map_one]

/-- Positive words suffice, since each generator has p-th power one. -/
theorem induction (P : U s → Prop) (unit : P 1)
    (step : ∀ b y, P y → P (gen s b * y)) (x : U s) : P x := by
  have hx : x ∈ closure (Set.range (gen s)) := by
    rw [show closure (Set.range (gen s)) = ⊤ from mark_gen (letter s)]
    exact mem_top _
  induction hx using closure_induction_left with
  | one => exact unit
  | mul_left x hx y _ ih =>
    obtain ⟨b,rfl⟩ := hx
    exact step _ _ ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨b,rfl⟩ := hx
    have h (i : ℕ) : P ((gen s b)^i*y) := by
      induction i with
      | zero => simpa using ih
      | succ i hi => rw [pow_succ',mul_assoc]; exact step _ _ hi
    have e : (gen s b)^(s.p-1) = (gen s b)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ,Nat.sub_add_cancel s.prime.pos,gen_power]
    simpa only [e] using h (s.p-1)

def level (n : ℕ) : Subgroup (U s) where
  carrier := {x | Deep n (ev s x - 1)}
  one_mem' := by
    simp only [Set.mem_ofPred_eq,map_one,sub_self]
    exact fun _ _ => by rw [coeff_zero]; rfl
  mul_mem' := by
    intro x y hx hy
    change Deep n (ev s x - 1) at hx
    change Deep n (ev s y - 1) at hy
    change Deep n (ev s (x*y) - 1)
    rw [map_mul,show ev s x * ev s y - 1 = (ev s x - 1) * ev s y + (ev s y - 1) by
      rw [sub_mul,one_mul]; abel]
    exact (hx.left _).add hy
  inv_mem' := by
    intro x hx
    change Deep n (ev s x - 1) at hx
    change Deep n (ev s x⁻¹ - 1)
    have h := hx.left (ev s x⁻¹)
    rw [sub_mul,one_mul,← map_mul,mul_inv_cancel,map_one] at h
    have z : Deep n (0 : Alg s) := fun _ _ => by rw [coeff_zero]; rfl
    simpa only [zero_sub,neg_sub] using z.sub h

theorem aug (u : U s) : Deep 1 (ev s u - 1) := by
  change u ∈ level s 1
  apply induction s _ (one_mem _)
  intro b y hy
  apply mul_mem _ hy
  change Deep 1 (ev s (gen s b) - 1)
  rw [ev_gen,add_sub_cancel_left]
  exact letter_deep s b

theorem power (u : U s) : u ^ s.p = 1 := by
  have h := unipotent s.prime s.bound (aug s u)
  rw [add_sub_cancel] at h
  apply ev_inj
  rw [map_pow,map_one,h]

theorem level_comm {n : ℕ} (u : U s) (hu : u ∈ level s n) (v : U s) :
    u * v * u⁻¹ * v⁻¹ ∈ level s (n+1) := by
  change Deep n (ev s u - 1) at hu
  have h₁ := hu.prod (aug s v)
  have h₂ := (aug s v).prod hu
  rw [Nat.add_comm] at h₂
  have h := h₁.sub h₂
  rw [show (ev s u - 1) * (ev s v - 1) - (ev s v - 1) * (ev s u - 1) =
      ev s u * ev s v - ev s v * ev s u by simp only [sub_mul,mul_sub,one_mul,mul_one]; abel] at h
  have he := (h.left (ev s u⁻¹)).left (ev s v⁻¹)
  rw [sub_mul,sub_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,← map_mul,
      mul_inv_cancel_right,mul_inv_cancel,map_one] at he
  exact he

theorem level_end {n : ℕ} (hn : s.c < n) : level s n = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  have h : Deep n (ev s u - 1) := hu
  exact mem_bot.mpr (ev_inj s ((sub_eq_zero.mp (h.zero hn)).trans (map_one _).symm))

theorem central (u : U s) (hu : u ∈ level s s.c) (v : U s) : Commute u v := by
  have h := level_comm s u hu v
  rw [level_end s (Nat.lt_succ_self _),mem_bot,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at h
  exact h

theorem variety : V s.c s.p (U s) := by
  have h (i : ℕ) : (⊤ : Subgroup (U s)).lowerCentralSeries i ≤ level s (i+1) := by
    induction i with
    | zero => exact fun u _ => aug s u
    | succ i ih =>
      rw [lowerCentralSeries_succ]
      exact commutator_le.mpr fun u hu v _ => level_comm s u (ih hu) v
  have : NeZero s.p := ⟨s.prime.ne_zero⟩
  exact ⟨inferInstance,eq_bot_iff.mpr ((h s.c).trans (level_end s (Nat.lt_succ_self _)).le),power s⟩

end Engel.NC
