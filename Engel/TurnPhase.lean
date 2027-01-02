module

public import Engel.GridDistance

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {ρ R : ℝ}

/-- Transport of ordered endpoints within one row. -/
def TurnRule (Y : Stage) (p : ℤ → Bool → Y.X) (sign : ℤ → ℤ) (valid : ℤ → Prop) (R : ℝ) :=
  ∀ j k, valid j → valid k →
    (sign j = sign k → Y.Fits (p j) (p k) (3*R)) ∧
    (sign j ≠ sign k → Y.Fits (p j) (fun i => p k (!i)) (3*R))

theorem turn_agreement (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ)
    (pos : 0 < R) (small : ρ ≤ R)
    {p q : ℤ → Bool → Y.X} {σ τ : ℤ → ℤ} {V : ℤ → Prop}
    (l : Y.TurnRule p σ V R) (r : Y.TurnRule q τ V R)
    (near : ∀ j, V j → ∀ i, dist (p j i) (q j i) ≤ 10^7*R)
    (far : ∀ j, V j → 10^9*R ≤ dist (p j false) (p j true))
    (j k : ℤ) (hj : V j) (hk : V k) : σ j = σ k ↔ τ j = τ k := by
  have a : Y.Fits (p j) (q j) (10^7*R) :=
    ⟨1,fun i => by rw [one_smul]; exact near j hj i⟩
  have b : Y.Fits (p k) (q k) (10^7*R) :=
    ⟨1,fun i => by rw [one_smul]; exact near k hk i⟩
  obtain ⟨ll,lr⟩ := l j k hj hk
  obtain ⟨rl,rr⟩ := r j k hj hk
  constructor
  · intro e
    by_contra n
    have h := Fits.conflict sq (ll e) ((a.trans (rr n)).trans b.symm.flip)
    linarith [far j hj]
  intro e
  by_contra n
  have h := Fits.conflict sq ((a.trans (rl e)).trans b.symm) (lr n)
  linarith [far j hj]

end Engel.Stage

namespace Engel.Alignment

def Valid (q n j : ℤ) : Prop := 1 ≤ j ∧ j ≤ 2*n ∧ ¬ n ∣ j ∧ ¬ 128 ∣ j+q

/-- The positive relative sign and the directed phase modulo 256
come from two more comparisons, at the indices 1 and 64. -/
theorem directed_phase (σ : ℤ → ℤ) (signs : Signs σ) (q v n : ℤ) (hn : n = 128 ∨ n = 256)
    (compare : ∀ j, Valid q n j → σ j = v * σ (j+q)) : v = 1 ∧ 256 ∣ q := by
  have div := phase σ signs q v n hn (fun j a b c d => compare j ⟨a,b,c,d⟩)
  have one := compare 1 (by unfold Valid; rcases hn with rfl|rfl <;> omega)
  rw [(signs 1 (by decide) 1).1 (by decide),
    (signs 1 (by decide) (1+q)).1 (by omega),mul_one] at one
  refine ⟨one.symm,?_⟩
  by_contra neg
  have t := compare 64 (by unfold Valid; rcases hn with rfl|rfl <;> omega)
  rw [(signs 64 (by decide) 64).1 (by decide),
    (signs 64 (by decide) (64+q)).2 (by omega),← one] at t
  norm_num at t

/-- Equation (21) and directed alignment. The two ordered endpoint
pairs at each index may have different representatives. -/
theorem turn_phase {Y : Stage} {ρ R : ℝ}
    (sq : ∀ g x, Y.disp g x ≤ Y.disp (g^2) x + 4*ρ)
    (pos : 0 < R) (small : ρ ≤ R) (σ : ℤ → ℤ) (signs : Signs σ)
    (binary : ∀ j, σ j = 1 ∨ σ j = -1)
    (q n : ℤ) (hn : n = 128 ∨ n = 256)
    (p t : ℤ → Bool → Y.X)
    (l : Y.TurnRule p σ (Valid q n) R)
    (r : Y.TurnRule t (fun j => σ (j+q)) (Valid q n) R)
    (near : ∀ j, Valid q n j → ∀ i, dist (p j i) (t j i) ≤ 10^7*R)
    (far : ∀ j, Valid q n j → 10^9*R ≤ dist (p j false) (p j true)) :
    (∃ v, ∀ j, Valid q n j → σ j = v * σ (j+q)) ∧
    256 ∣ q ∧ ∀ j, Valid q n j → σ j = σ (j+q) := by
  have ref : ∃ k, Valid q n k := by
    by_cases e : 128 ∣ 1+q
    · exact ⟨2,by unfold Valid; rcases hn with rfl|rfl <;> omega⟩
    exact ⟨1,by unfold Valid; rcases hn with rfl|rfl <;> omega⟩
  obtain ⟨k,hk⟩ := ref
  have ratio (j : ℤ) (hj : Valid q n j) : σ j = σ k * σ (k+q) * σ (j+q) := by
    have e : σ j = σ k ↔ σ (j+q) = σ (k+q) := Stage.turn_agreement sq pos small l r near far j k hj hk
    have h1 := binary j
    have h2 := binary (j+q)
    rcases binary k with a|a <;> rcases binary (k+q) with b|b <;>
      rw [a,b] <;> norm_num <;> omega
  obtain ⟨v,div⟩ := directed_phase σ signs q _ n hn ratio
  refine ⟨⟨_,ratio⟩,div,fun j hj => ?_⟩
  simpa only [v,one_mul] using ratio j hj

end Engel.Alignment
