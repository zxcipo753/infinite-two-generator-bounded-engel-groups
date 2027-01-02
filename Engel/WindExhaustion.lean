module

public import Engel.WindStep

@[expose] public section

namespace Engel.Stage.Rotors
open Subgroup

variable {Y : Stage} {D ρ : ℝ} (R : Y.Rotors D ρ)

def Origin : Prop := ∀ a ∈ R.A, 100*D ≤ dist a Y.base

/-- A coarse cut property, also valid for a non-geodesic length space. -/
def Cuts (Y : Stage) (D : ℝ) : Prop :=
  ∀ x : Y.X, ∀ t, 0 ≤ t → t ≤ dist Y.base x →
    ∃ z, dist Y.base z ≤ t ∧ dist z x ≤ dist Y.base x - t + D

def start (base : R.Origin) : R.Wind where
  H := ⊥
  O := {Y.base}
  stable := by
    intro g hg u hu
    rw [mem_bot.mp hg,one_smul]; exact hu
  good := fun _ h => Or.inl (mem_bot.mp h)
  clear := by
    rintro a ha _ _ rfl _ rfl
    rw [gp,dist_self]
    linarith [base a ha]

def wheel (base : R.Origin) : ℕ → R.Wind
  | 0 => R.start base
  | n+1 => (wheel base n).advance

variable {R} (base : R.Origin)

theorem nested : Monotone (fun n => (R.wheel base n).H) :=
  monotone_nat_of_le_succ fun i => (R.wheel base i).subgroup

theorem expansion (cut : Cuts Y D) (n : ℕ) (x : Y.X) (hx : dist Y.base x ≤ n*D) :
    x ∈ (R.wheel base n).O := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hx
    exact Set.mem_singleton_iff.mpr (dist_eq_zero.mp (le_antisymm hx dist_nonneg)).symm
  | succ n ih =>
    rw [Nat.cast_succ] at hx
    rw [wheel]
    by_cases h : dist Y.base x ≤ n*D
    · exact Wind.grow (ih _ h) (by rw [dist_self]; linarith [R.delta])
    obtain ⟨z,near,e⟩ := cut x _ (mul_nonneg (Nat.cast_nonneg n) R.delta.le) (le_of_not_ge h)
    exact Wind.grow (ih _ near) (by rw [dist_comm]; linarith [R.delta])

include base in
theorem eventual (cut : Cuts Y D) (a : Y.X) (ha : a ∈ R.A) :
    ∃ n, R.N a ≤ (R.wheel base n).H := by
  obtain ⟨n,hn⟩ := exists_nat_gt (dist Y.base a / D)
  exact ⟨n,Wind.covers ha (expansion base cut n a ((div_lt_iff₀ R.delta).mp hn).le)⟩

include base in
theorem exhaust (cut : Cuts Y D) (S : Set Y.G)
    (localize : ∀ g ∈ S, ∃ a ∈ R.A, g ∈ R.N a) (g : Y.G) (hg : g ∈ normalClosure S) :
    R.Good g := by
  suffices ∃ n, g ∈ (R.wheel base n).H by
    obtain ⟨n,m⟩ := this
    exact (R.wheel base n).good _ m
  induction hg using Subgroup.closure_induction with
  | mem g m =>
    obtain ⟨h,hh,con⟩ := Group.mem_conjugatesOfSet_iff.mp m
    obtain ⟨v,rfl⟩ := isConj_iff.mp con
    obtain ⟨a,ha,e⟩ := localize h hh
    obtain ⟨n,sub⟩ := eventual base cut _ (R.inv a ha v)
    exact ⟨n,sub (R.conj a ha v h e)⟩
  | one => exact ⟨0,one_mem _⟩
  | mul x y _ _ h k =>
    obtain ⟨n,p⟩ := h
    obtain ⟨m,q⟩ := k
    exact ⟨max n m,mul_mem (nested base (le_max_left n m) p) (nested base (le_max_right n m) q)⟩
  | inv x _ h =>
    obtain ⟨n,m⟩ := h
    exact ⟨n,inv_mem m⟩

end Engel.Stage.Rotors
