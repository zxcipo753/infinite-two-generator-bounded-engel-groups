module

public import Engel.CentralRun

@[expose] public section

namespace Engel.Stage.AxisSequence
open Cone
variable {Z : Stage} {a b : Z.G} {γ : ℝ → Z.X} {t B : ℝ}
    (S : Z.AxisSequence a b γ B)
    (hyp : Hyperbolic Z.X (10^8)) (ax : Z.AxisLine a γ)
    (st : Z.Stable a t) (long : 10^25 ≤ t) (conj : IsConj a b)
    (ctrl : Z.ReversalControl a γ t)

noncomputable def gap (i : ℕ) := lineGap γ (S.β i)

include hyp ax st long conj ctrl in
theorem measured_bounds (width : Z.AxisWidth) {R N M : ℕ} {U : ℝ}
    (first : 2*(B+1000*10^8) ≤ N*t) (cap : U+2*10^20 < 2^M) (pos : 0 < R)
    (bounded : ∀ j < R, ¬ Z.elementary a (W a b j) ∧ Z.energy a (W a b j) ≤ U) :
    AxisBounds R t S.span S.gap (10^16) N M := by
  have ne := fun j hj => (bounded j hj).1
  have sh := fun j => stable_conjugate st (Z.conj_W a b conj j)
  have inf := stable_infinite st (by linarith)
  refine ⟨by norm_num,by linarith,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold span
    linarith [S.cap 0 (ne 0 pos)]
  · intro i hi
    exact (gap_energy width ax (S.axis i) inf (stable_infinite (sh i) (by linarith))).trans_lt
      ((add_le_add_left (bounded i hi).2 _).trans_lt cap)
  · exact fun _ _ => gap_lower (fun _ _ => dist_nonneg)
  · intro i hi far
    unfold gap at far
    exact ((S.primary i (ne i hi)).small hyp (by norm_num) ax.1 (S.axis i).1
      (by linarith)).trans (by norm_num)
  · intro i hi low
    have e := ne i (by omega)
    unfold gap span
    unfold span at low
    rw [S.step i]
    linarith [gap_growth hyp (by norm_num) ax.1 (S.axis i) (sh i) (S.primary i e)
      (S.secondary i e) (by linarith)]
  · intro i hi high
    have e := ne i (by omega)
    have next := S.primary (i+1) (ne _ hi)
    rw [S.step] at next
    unfold span at high ⊢
    linarith [(abs_le.mp (span_decay hyp (by norm_num) ax.1 (S.axis i) (sh i)
      (by linarith) (S.primary i e) (S.secondary i e) (by linarith) next)).2]
  · exact fun i hi => S.restart hyp ax st long conj ctrl (ne i (by omega)) (ne _ hi)
  intro i hi
  by_contra! none
  apply S.no_ten hyp ax st long conj ctrl (k := i) (fun j _ _ => ne j (by omega))
  intro j lo high
  have e := none j lo high
  rw [abs_le]; constructor <;> linarith

end Engel.Stage.AxisSequence
