module

public import Engel.FirstFilling
public import Engel.ApexConsequences

@[expose] public section

namespace Engel
open Subgroup Bounds NC

/-- The marked words are obtained by iteration. Propagating just one
short nonidentity word suffices for infinitude at the later stages:
a perfect finite group of exponent dividing a prime is trivial. -/
def iterateMarks {Y : ℕ → Stage} (f : ∀ i, (Y i).G →* (Y (i+1)).G) (q : Words →* (Y 0).G) :
    ∀ i, Words →* (Y i).G
  | 0 => q
  | i+1 => (f i).comp (iterateMarks f q i)

/-- Construct the sequence used in Section 11 from actions and the
geometric selection and projection inputs. The first cone has trivial
local groups. In the empty case the map is injective with no nodes. -/
theorem assemble (d : Scales) (u b : ℕ) (r : Size)
    (sc : d.s = 10^27) (cap : d.U = (Bounds.U u:ℝ)) (cls : d.c = r.c)
    (Y : ℕ → Stage) [∀ i, ProperSpace (Y i).X] [∀ i, ProperlyDiscontinuousSMul (Y i).G (Y i).X]
    (cover : ∀ i, (Y i).CompactCover) (seg : ∀ i, (Y i).Segments)
    (hyp : ∀ i, Hyperbolic (Y i).X (10^8))
    (f : ∀ i, (Y i).G →* (Y (i+1)).G)
    (A : ∀ i, ConeAction (Y i) (Y (i+1)) (f i) (invEps u) (10^35))
    (base : ∀ i, (A i).project ((A i).base (Y i).base) = (Y (i+1)).base)
    (q : Words →* (Y 0).G) (gen : Function.Surjective q)
    (seed : ∃ w, q w ≠ 1 ∧ (Y 0).disp (q w) (Y 0).base ≤ 2*10^31)
    (start : ∀ a : (Y 0).G, IsOfFinOrder a → a = 1)
    (tree : ∀ a t, (Y 0).Stable a t → 0 < t → d.s/100 ≤ t)
    (first : ∀ j, f 0 (q (initial j b)) = 1)
    (tips : ∀ v : (A 0).nodes, ∀ g : (Y 1).G, g • v.val = v.val → g = 1)
    (models : ∀ i, 0 < i → ∀ v, (A i).Compatible v r)
    (lengths : ∀ i, 0 < i → (A i).LengthFloor)
    (empty : ∀ i, 0 < i → IsEmpty (A i).nodes → Function.Injective (f i))
    (kill : ∀ i a, ¬ IsOfFinOrder a → ∀ t, (Y i).Stable a t → t ≤ 10^31 →
      IsOfFinOrder (f i a))
    (selects : ∀ i, 0 < i → ∀ a h, IsOfFinOrder a → IsOfFinOrder h →
      d.ell ≤ (Y i).energy a h → (Y i).energy a h ≤ 3*d.ell →
      ∃ v : (A i).nodes, f i a • v.val = v.val ∧ f i (W a h d.m) • v.val = v.val)
    (proj : ∀ i a h t, (Y i).Stable a t → d.s/100 ≤ t → IsConj a h →
      ∃ q g H N M, N + M + 12 ≤ d.R ∧ ∀ l : ℕ, 0 < l →
        (∀ j < l, ¬ (Y i).elementary a (W a h j) ∧ (Y i).energy a (W a h j) ≤ d.U) →
          AxisBounds l t q g H N M) :
    (∃ s : MarkedSequence d r.p b, s.Later ∧ s.Y = Y) ∧
    (∀ i a h t l, (Y i).Stable a t → IsConj a h →
      (∀ j < l, ¬ (Y i).elementary a (W a h j) ∧ (Y i).energy a (W a h j) ≤ d.U) →
      (d.s/100 ≤ t → l < d.R) ∧ (0 < t → t < d.s/100 → l < 3*d.R)) ∧
    (∀ i a h, IsOfFinOrder a → IsConj a h → (Y i).energy a h ≤ d.s →
      f i (W a h (d.index-1)) = f i a) ∧
    ∀ k ≥ d.index, Infinite (B k r.p) ∧ Monoid.exponent (B k r.p) = r.p ∧
      (OrderClasses (B k r.p) r.p).Infinite ∧
      ∃ (S : Type) (_ : Group S) (j : B k r.p →* S), Function.Surjective j ∧
        closure (Set.range (j ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
        ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = r.p := by
  have big : 2 ≤ (invEps u:ℝ) := (by norm_num : (2:ℝ) ≤ 10^20).trans (width u)
  have hl : 1 ≤ (invEps u:ℝ) := by linarith
  let π := iterateMarks f q
  have compat (i : ℕ) (w : Words) : f i (π i w) = π (i+1) w := rfl
  have onto (i : ℕ) : Function.Surjective (π i) := by
    induction i with
    | zero => exact gen
    | succ i ih => exact (A i).epi.comp ih
  have hist (i : ℕ) : History r.c r.p (Y i).G := by
    induction i with
    | zero => exact first_history start
    | succ i ih =>
      by_cases hi : 0 < i
      · exact History.next (f i) ih ((A i).history_step hl (models i hi) (lengths i hi)
          ih (seg i) (hyp i) (seg _) (hyp _))
      obtain rfl : i = 0 := by omega
      exact first_history
        ((A 0).initial_torsion start tips (seg 1) (hyp 1) (b := 10^15)
          (by norm_num) (by norm_num) (by norm_num))
  have est (i : ℕ) : Estimates d (Y i) :=
    Stage.geometric_estimates d (cls.symm ▸ hist i) (odd r)
      (by rw [cls]; have := r.two; omega) (cover i) (seg i) (hyp i)
      (by norm_num) (by rw [sc]; norm_num) (proj i)
  have pass (i : ℕ) : Passage d (Y i) (Y (i+1)) (f i) := by
    constructor
    · intro a h ha hh lo hi
      by_cases ip : 0 < i
      · obtain ⟨v,va,vw⟩ := selects i ip a h ha hh lo hi
        have e := (A i).apex_variety (hist i) v (models i ip v)
        rw [cls]
        exact ⟨_,e.1,va,vw,e.2.1⟩
      obtain rfl : i = 0 := by omega
      have z := (Y 0).energy_le a h (Y 0).base
      rw [start a ha,start h hh,Stage.disp,one_smul,dist_self,max_self] at z
      rw [start a ha,start h hh] at lo
      exfalso
      linarith [d.gap,d.pos]
    · intro a ha
      obtain ⟨t,ht,h⟩ := Stage.preimage_length (Z := Y (i+1)) (kill i) a ha
      exact ⟨t,by rw [sc]; linarith,h⟩
    intro a h k hc short
    rw [sc] at short
    rw [cap]
    by_cases ip : 0 < i
    · obtain ⟨x,y,hx,hy,hc',lift⟩ := ConeAction.lift_at_scale u (A i)
        (fun v => (A i).model_of_compatible v (models i ip v)) (lengths i ip)
        (seg i) (hyp i) (seg _) (hyp _) a h k short
      exact ⟨x,y,hx,hy,fun a => hc' a hc,fun j hj => (lift j hj).2⟩
    obtain rfl : i = 0 := by omega
    obtain ⟨x,y,hx,hy,hc',lift⟩ := ConeAction.initial_lift u (A 0) start (seg _) (hyp _) a h k short
    exact ⟨x,y,hx,hy,fun a => hc' a hc,fun j hj => (lift j hj).2⟩
  have half (w : Words) (i : ℕ) : (Y (i+1)).disp (π (i+1) w) (Y (i+1)).base ≤
      (Y i).disp (π i w) (Y i).base/2 := (A i).contracted big (base i) _
  obtain ⟨w,hw,move⟩ := seed
  have survives (i : ℕ) : π i w ≠ 1 ∧ (Y i).disp (π i w) (Y i).base ≤ 2*10^31 := by
    induction i with
    | zero => exact ⟨hw,move⟩
    | succ i ih =>
      exact ⟨(A i).survives hl (Y i).base (π i w) ih.1 (by linarith [ih.2]),by linarith [half w i,ih.2]⟩
  have infinite (i : ℕ) : Infinite (Y i).G := by
    have : Nontrivial (Y i).G := ⟨⟨_,_,(survives i).1⟩⟩
    cases i with
    | zero =>
      constructor
      intro fin
      exact hw (start _ (isOfFinOrder_of_finite _))
    | succ i =>
      have rel (j : Bool) : π (i+1) (initial j b) = 1 := by
        clear this
        induction i with
        | zero => exact first j
        | succ i ih => rw [← compat,ih,map_one]
      have := initial_perfect _ (onto _) rel
      constructor
      intro fin
      exact (perfect_infinite r.prime (fun x : (Y (i+1)).G =>
        torsion_power (hist _) x (isOfFinOrder_of_finite _))).not_finite fin
  let s : MarkedSequence d r.p b :=
    ⟨⟨Y,f,start,tree,est,pass⟩,π,onto,compat,infinite,fun i => torsion_power (hist i),half,first⟩
  have charts (i : ℕ) (hi : 0 < i) : ChartTransition (Y i) (Y (i+1)) (f i) r.p := by
    rcases isEmpty_or_nonempty (A i).nodes with e|non
    · exact Or.inl ⟨empty i hi e,(A i).epi⟩
    obtain ⟨v⟩ := non
    exact (A i).transition (by linarith) (b := 10^15) (by decide) (ConeAction.room (by decide))
      (cutoff_gap _ (by decide)) (fun v => (A i).model_of_compatible v (models i hi v))
      (lengths i hi) v (seg i) (hyp i) ((by norm_num : 4*(10:ℝ)^8 ≤ 2*((10^15:ℕ):ℝ)).trans
        (le_mul_of_one_le_left (by positivity) hl)) (hyp _) (by norm_num)
  have later := s.later_of_charts r.prime.pos cover charts
  refine ⟨⟨s,later,rfl⟩,?_,sharp_index s.toSequence,?_⟩
  · intro i a h t l len conj short
    exact ⟨fun h => large_exit (est i) len h conj short,
      fun pos small => short_exit s.toSequence i len pos small conj short⟩
  intro k hk
  have inf := s.infinite_presented hk
  exact ⟨inf,exact_exponent r.prime power_B,s.presented_classes later r.prime hk,
    s.simple r.prime hk⟩

end Engel
