module

public import Engel.ReversalControl

@[expose] public section

namespace Engel.Stage.AxisSequence
open Cone
variable {Z : Stage} {a b : Z.G} {γ : ℝ → Z.X} {t B : ℝ}
    (S : Z.AxisSequence a b γ B)
    (hyp : Hyperbolic Z.X (10^8)) (ax : Z.AxisLine a γ)
    (st : Z.Stable a t) (long : 10^25 ≤ t) (conj : IsConj a b)
    (ctrl : Z.ReversalControl a γ t)

noncomputable def span (i : ℕ) := S.n i-S.m i

def Positive (i : ℕ) : Prop := ∀ u : ℝ, 0 ≤ u → u ≤ S.r i-S.l i →
    dist (γ (S.n i-u)) (S.β i (S.r i-u)) ≤ 10000*10^8

include hyp ax st long conj in
theorem transition {i : ℕ} (ne : ¬ Z.elementary a (W a b i))
    (ne' : ¬ Z.elementary a (W a b (i+1))) (central : |S.span i-t| ≤ 10^16)
    (large : t-10^16 ≤ S.span (i+1)) :
    ¬ S.Positive (i+1) ∧ ∃ (σ : ℤ) (v : ℝ),
      ((σ = 1 ∧ S.Positive i) ∨ (σ = -1 ∧ v = S.m i)) ∧
      Z.Reversal γ (W a b i) v t (S.span (i+1)) σ ∧
      (σ = -1 → |S.m (i+1)-(v-S.span (i+1))| ≤ 10*10^16) := by
  have x := S.primary i ne
  have y := S.secondary i ne
  have x' := S.primary (i+1) ne'
  have y' := S.secondary (i+1) ne'
  rw [S.step] at x' y'
  unfold span at central large
  obtain ⟨σ,v,sign,matchγ⟩ := x.matching y hyp (by norm_num) ax.1 (S.axis i).1
    (by linarith [(abs_le.mp central).1])
  have unit : σ = 1 ∨ σ = -1 := sign.imp And.left And.left
  obtain ⟨rev,last,neg⟩ := projection_reversal hyp ax.1 (S.axis i)
    (stable_conjugate st (Z.conj_W a b conj i)) long x y central unit matchγ x' large
  refine ⟨?_,σ,v,?_,rev,last⟩
  · unfold Positive
    rw [S.step]
    exact neg _ _ y'
  rcases sign with ⟨rfl,rfl⟩|e
  · exact Or.inl ⟨rfl,by simpa only [Positive,Int.cast_one,one_mul] using matchγ⟩
  exact Or.inr e

include hyp ax st long conj ctrl in
theorem restart {i : ℕ} (ne : ¬ Z.elementary a (W a b i))
    (ne' : ¬ Z.elementary a (W a b (i+1))) (low : t-10^16 ≤ S.span i)
    (high : S.span i ≤ t+10^16) : S.span (i+1) < 2*t-4*10^16 := by
  by_contra! big
  obtain ⟨_,σ,v,sign,rev,_⟩ := S.transition hyp ax st long conj ne ne'
    (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith)
  exact big.not_gt (ctrl.stop (sign.imp And.left And.left) rev)

include hyp ax st long conj ctrl in
theorem no_ten {k : ℕ} (ne : ∀ i, k ≤ i → i ≤ k+9 → ¬ Z.elementary a (W a b i))
    (central : ∀ i, k ≤ i → i ≤ k+9 → |S.span i-t| ≤ 10^16) : False := by
  have step (i : ℕ) (lo : k ≤ i) (hi : i ≤ k+8) :=
    S.transition hyp ax st long conj (ne i lo (by omega)) (ne _ (by omega) (by omega))
      (central i lo (by omega)) (by linarith [(abs_le.mp (central (i+1) (by omega) (by omega))).1])
  have reverse (i : ℕ) (hi : i < 8) :
      Z.Reversal γ (W a b (k+1+i)) (S.m (k+1+i)) t (S.span (k+1+i+1)) (-1) ∧
      |S.m (k+1+i+1)-(S.m (k+1+i)-S.span (k+1+i+1))| ≤ 10*10^16 := by
    have neg := (step (k+i) (by omega) (by omega)).1
    rw [show k+i+1 = k+1+i by omega] at neg
    obtain ⟨_,σ,v,sign,rev,pos⟩ := step (k+1+i) (by omega) (by omega)
    rcases sign with ⟨_,e⟩|⟨rfl,rfl⟩
    · exact (neg e).elim
    exact ⟨rev,pos rfl⟩
  apply ctrl.exclude (W a b (k+1)) (fun i => S.m (k+1+i)) (fun i => S.span (k+1+i+1))
  · intro i hi
    rw [← W_add]
    exact (reverse i hi).1
  · intro i hi
    linarith [(abs_le.mp (central (k+1+i+1) (by omega) (by omega))).1]
  intro i hi
  rw [← Nat.add_assoc,abs_le]
  have v := abs_le.mp (reverse i (by omega)).2
  have u := abs_le.mp (central (k+1+i+1) (by omega) (by omega))
  constructor <;> linarith

end Engel.Stage.AxisSequence
