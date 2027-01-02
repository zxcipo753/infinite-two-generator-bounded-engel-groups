module

public import Engel.FiniteLimit

@[expose] public section

namespace Engel.Parameters
set_option exponentiation.threshold 4096

theorem growth (x U : ℕ) (hx : 12 ≤ x) (hu : U ≤ 2^(52*x)) :
    (U : ℝ) < (3/2:ℝ)^(x^4) * 10^27 := by
  have he : 2*(52*x) ≤ x^4 := by
    have h : 12^3 ≤ x^3 := Nat.pow_le_pow_left hx _
    rw [show (4:ℕ) = 3+1 by decide,pow_succ]
    exact (show 2*(52*x) = 104*x by ring).le.trans (Nat.mul_le_mul_right _ (by omega))
  calc
    (U : ℝ) ≤ (2:ℝ)^(52*x) := by exact_mod_cast hu
    _ ≤ ((3/2:ℝ)^2)^(52*x) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (3/2:ℝ)^(2*(52*x)) := (pow_mul _ _ _).symm
    _ ≤ (3/2:ℝ)^(x^4) := pow_le_pow_right₀ (by norm_num) he
    _ < _ := lt_mul_of_one_lt_right (by positivity) (by norm_num)

theorem gap_aux (m z : ℕ) (hz : 0 < z) :
    3 * 10^27 < ((10^120 * 2^(10*m) * z^2 : ℕ) : ℝ) / 2^m := by
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 2^m)).mpr
  have h : 3 * 10^27 * 2^m < 10^120 * 2^(10*m) * z^2 := by
    apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (pow_pos hz 2))
    exact Nat.mul_lt_mul_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (by omega))
      (by positivity)
  exact_mod_cast h

theorem upper_aux (m l u : ℕ) (h : l ≤ u) : (l:ℝ)/2^m ≤ u := by
  have he : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  exact (div_le_self (by positivity) he).trans (by exact_mod_cast h)

theorem length_le_energy (r : ℕ) : L r ≤ U₀ r :=
  (Nat.le_mul_of_pos_left (L r) (show 0 < 10^1010 by positivity)).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))

/-- All fields in the numerical interface of Sections 10 and 11
are instantiated at the manuscript values. -/
noncomputable def make (r : ℕ) (hu : U₀ r ≤ 2^(52*c r)) : Scales where
  c := c r
  m := m r
  R := (c r)^4
  s := 10^27
  ell := (L r : ℝ)/2^(m r)
  U := U₀ r
  pos := by norm_num
  gap := gap_aux (m r) _ (Nat.add_pos_right _ (pow_pos (by decide) _))
  upper := upper_aux _ _ _ (length_le_energy _)
  growth_cap := growth _ _ (large _) hu
  count := pow_pos (lt_of_lt_of_le (by decide : 0 < 12) (large _)) _

theorem make_index (r : ℕ) (hu : U₀ r ≤ 2^(52*c r)) : (make r hu).n = n r := rfl

noncomputable def scales := make (10^35) (energy_bound _ (by decide)
  (Nat.pow_le_pow_right (by decide) (by decide)) (by decide))

theorem scales_index : scales.n = n (10^35) := by unfold scales; apply make_index

local notation "N★" => (2^(10^36 : ℕ) : ℕ)

theorem scales_comparison : scales.n < N★ ∧ P (10^35) < 2^N★ := by
  exact ⟨scales_index.trans_lt comparison.1,comparison.2⟩

/-- A torsion-free reduction at the specified scales with no
conjugacy-class, birth, Wilson, or uniform floor input. -/
theorem from_sequences
    (build : ∀ p : ℕ, p.Prime → P (10^35) < p →
      ∃ (s : Sequence scales) (π : ∀ i, Words →* (s.Y i).G),
        (∀ i, Function.Surjective (π i)) ∧
        (∀ i w, s.f i (π i w) = π (i+1) w) ∧
        (∀ i, Infinite (s.Y i).G) ∧
        (∀ i (a : (s.Y i).G), IsOfFinOrder a → a^p = 1) ∧
        (∀ w i, (s.Y (i+1)).disp (π (i+1) w) (s.Y (i+1)).base ≤
          (s.Y i).disp (π i w) (s.Y i).base / 2)) :
    ∃ (G : Type) (_ : Group G) (z : Bool → G), Subgroup.closure (Set.range z) = ⊤ ∧
      TorsionFree G ∧ Law N★ G ∧ ¬ LocallyNilpotent G := by
  apply torsion_free_reduction (P := P (10^35))
  intro p hp h
  obtain ⟨s,π,f,g,i,t,l⟩ := build p hp h
  exact s.infinite_B π f g i t l scales_comparison.1.le

end Engel.Parameters
