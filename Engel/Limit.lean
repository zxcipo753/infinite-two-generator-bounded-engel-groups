module

public import Engel.Stages
public import Engel.Section

@[expose] public section

/-! Passing to the union of the stage kernels. Nonconjugacy at birth
survives because every possible conjugator is represented by a word. -/
namespace Engel
open Filter Subgroup
open scoped Topology

variable {d : Scales} {p : ℕ}

structure Tower (d : Scales) (p : ℕ) extends Sequence d where
  π : ∀ i, Words →* (Y i).G
  onto : ∀ i, Function.Surjective (π i)
  commute : ∀ i w, f i (π i w) = π (i+1) w
  shrink : ∀ w, Tendsto (fun i => (Y i).disp (π i w) (Y i).base) atTop (𝓝 0)
  floor : ∃ δ : ℝ, 0 < δ ∧ ∀ i (a : (Y i).G), a ^ p ≠ 1 → δ ≤ (Y i).disp a (Y i).base
  outside_power_law : ∀ i, ∃ a : (Y i).G, a^p ≠ 1
  reflect : ∀ i (a b : (Y i).G), a^p = 1 → b^p = 1 →
    IsConj (f i a) (f i b) → IsConj a b
  new_element : ∀ i (a : (Y i).G), a^p ≠ 1 → (f i a)^p = 1 →
    ∃ b : (Y (i+1)).G, b^p = 1 ∧ ∀ x : (Y i).G, x^p = 1 → ¬ IsConj (f i x) b

def OrderClasses (G : Type) [Group G] (p : ℕ) : Set (ConjClasses G) :=
  ConjClasses.mk '' {x : G | orderOf x = p}

namespace Tower
variable (s : Tower d p)

def kernel : Subgroup Words where
  carrier := {w | ∀ᶠ i in atTop, s.π i w = 1}
  one_mem' := Eventually.of_forall fun _ => map_one _
  mul_mem' := fun ha hb => (Eventually.and ha hb).mono fun _ h => by
    rw [map_mul,h.1,h.2,one_mul]
  inv_mem' := fun ha => Eventually.mono ha fun _ h => by rw [map_inv,h,inv_one]

instance normal_kernel : s.kernel.Normal where
  conj_mem := fun _ ha _ => Eventually.mono ha fun _ h => by
    rw [map_mul,map_mul,h,mul_one,map_inv,mul_inv_cancel]

abbrev Limit := Words ⧸ s.kernel

theorem persists {i j : ℕ} {w : Words} (h : s.π i w = 1) (hij : i ≤ j) :
    s.π j w = 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [← s.commute,ih,map_one]

theorem union_kernel (w : Words) : w ∈ s.kernel ↔ ∃ i, s.π i w = 1 := by
  constructor
  · intro hw
    obtain ⟨N,hN⟩ := eventually_atTop.mp hw
    exact ⟨N,hN N le_rfl⟩
  · rintro ⟨i,hi⟩
    exact eventually_atTop.mpr ⟨i,fun _ => s.persists hi⟩

theorem eventually_power (w : Words) : ∀ᶠ i in atTop, (s.π i w)^p = 1 := by
  obtain ⟨δ,hδ,h⟩ := s.floor
  exact ((s.shrink w).eventually_lt_const hδ).mono fun i hi =>
    by_contra fun hn => hi.not_ge (h i _ hn)

theorem limit_power (x : s.Limit) : x^p = 1 := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective s.kernel x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ((s.eventually_power w).mono fun i hi =>
    by rw [map_pow,hi])

theorem limit_law (hp : p.Prime) {k : ℕ} (hk : d.n ≤ k) : Law k s.Limit := by
  apply (law_iff k).mpr
  intro a b
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective s.kernel a
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective s.kernel b
  apply W_persist _ hk
  rw [← map_W,← mul_inv_eq_one,← map_inv,← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply (s.union_kernel _).mpr
  let h := b*a*b⁻¹
  obtain ⟨i,hp',h₁,h₂⟩ := ((s.eventually_power a).and
    (((s.shrink a).eventually_lt_const d.pos).and ((s.shrink h).eventually_lt_const d.pos))).exists
  have hx : IsOfFinOrder (s.π i a) := isOfFinOrder_iff_pow_eq_one.mpr ⟨p,hp.pos,hp'⟩
  have hc : IsConj (s.π i a) (s.π i h) := isConj_iff.mpr
    ⟨s.π i b,by unfold h; rw [map_mul,map_mul,map_inv]⟩
  have he := ((s.Y i).energy_le (s.π i a) (s.π i h) (s.Y i).base).trans
    (max_le h₁.le h₂.le)
  have hu := uniform_index s.toSequence i _ _ hx hc he
  refine ⟨i+1,?_⟩
  rw [map_mul,map_inv,mul_inv_eq_one,← s.commute,← s.commute]
  have hw : W a b d.n = W a h (d.n-1) := by
    calc
      _ = W a b (1 + (d.n-1)) := by rw [show 1 + (d.n-1) = d.n by unfold Scales.n; omega]
      _ = _ := W_add a b 1 _
  rw [hw,map_W]
  exact hu

def birth (i : ℕ) (w : Words) : Prop :=
  (s.π (i+1) w)^p = 1 ∧ ∀ x : (s.Y i).G, x^p = 1 → ¬ IsConj (s.f i x) (s.π (i+1) w)

theorem many_births : Set.Infinite {i | ∃ w, s.birth i w} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨a,ha⟩ := s.outside_power_law (N+1)
  obtain ⟨w,rfl⟩ := s.onto _ a
  obtain ⟨i,hi,hp⟩ := ((eventually_ge_atTop (N+1)).and (s.eventually_power w)).exists
  by_contra! hn
  apply ha
  clear ha
  induction i, hi using Nat.le_induction with
  | base => exact hp
  | succ j hj ih =>
    apply ih
    by_contra h
    rw [← s.commute] at hp
    obtain ⟨b,hb,hnew⟩ := s.new_element j _ h hp
    obtain ⟨v,rfl⟩ := s.onto _ b
    exact (not_le.mpr hj) (hn j ⟨v,hb,hnew⟩)

theorem persists_power {w : Words} {i j : ℕ} (hx : (s.π i w)^p = 1) (hij : i ≤ j) :
    (s.π j w)^p = 1 := by
  rw [← map_pow] at hx ⊢
  exact s.persists hx hij

theorem reflect_later {w v : Words} {i j : ℕ} (hw : (s.π i w)^p = 1)
    (hv : (s.π i v)^p = 1) (hij : i ≤ j) (hc : IsConj (s.π j w) (s.π j v)) :
    IsConj (s.π i w) (s.π i v) := by
  induction j, hij using Nat.le_induction with
  | base => exact hc
  | succ j hj ih =>
    apply ih
    apply s.reflect j _ _ (s.persists_power hw hj) (s.persists_power hv hj)
    rwa [s.commute,s.commute]

theorem reflect_limit {w v : Words} {i : ℕ} (hw : (s.π i w)^p = 1)
    (hv : (s.π i v)^p = 1)
    (hc : IsConj (QuotientGroup.mk' s.kernel w) (QuotientGroup.mk' s.kernel v)) :
    IsConj (s.π i w) (s.π i v) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp hc
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective _ g
  rw [← map_inv,← map_mul,← map_mul,← mul_inv_eq_one,← map_inv,← map_mul] at hg
  have he : ∀ᶠ j in atTop, s.π j (u*w*u⁻¹*v⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff (N := s.kernel) _).mp hg
  obtain ⟨j,hj,h⟩ := ((eventually_ge_atTop i).and he).exists
  rw [map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,map_inv] at h
  exact s.reflect_later hw hv hj (isConj_iff.mpr ⟨_,h⟩)

theorem many_classes (hp : p.Prime) {G : Type} [Group G]
    (φ : Words →* G) (q : G →* s.Limit) (he : ∀ w, q (φ w) = QuotientGroup.mk' s.kernel w)
    (powG : ∀ x : G, x^p = 1) : (OrderClasses G p).Infinite := by
  let I := {i | ∃ w, s.birth i w}
  have : Infinite I := Set.infinite_coe_iff.mpr s.many_births
  choose w hw using (fun i : I => i.property)
  let cls (i : I) := ConjClasses.mk (φ (w i))
  have lift {i j : I} (hc : cls i = cls j) :
      IsConj (QuotientGroup.mk' s.kernel (w i)) (QuotientGroup.mk' s.kernel (w j)) := by
    obtain ⟨u,hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
    exact isConj_iff.mpr ⟨q u,by rw [← he,← he,← map_inv,← map_mul,← map_mul,hu]⟩
  have sep (i j : I) (h : i.val < j.val) : cls i ≠ cls j := by
    intro hc
    have h₁ := s.persists_power (hw i).1 (show i.val+1 ≤ j.val from h)
    have h₂ := s.reflect_limit (s.persists_power h₁ (Nat.le_succ _)) (hw j).1 (lift hc)
    exact (hw j).2 _ h₁ (by rwa [s.commute])
  have inj : Function.Injective cls := by
    intro i j h
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact (sep i j lt h).elim
    · exact Subtype.ext eq
    · exact (sep j i gt h.symm).elim
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  refine ⟨φ (w i),prime_order hp (powG _) ?_,rfl⟩
  intro h
  have hv := (hw i).1
  have hc : IsConj (QuotientGroup.mk' s.kernel 1) (QuotientGroup.mk' s.kernel (w i)) := by
    rw [map_one,← he,h,map_one]
  have hh := s.reflect_limit (w := 1) (by rw [map_one,one_pow]) hv hc
  exact (hw i).2 1 (one_pow p) (by rw [map_one]; rwa [map_one] at hh)

theorem presented_surjection (hp : p.Prime) {k : ℕ} (hk : d.n ≤ k) :
    ∃ q : B k p →* s.Limit, Function.Surjective q ∧
      ∀ w, q (PresentedGroup.mk _ w) = QuotientGroup.mk' s.kernel w := by
  obtain ⟨q,h⟩ := descend (QuotientGroup.mk' s.kernel) s.limit_power (s.limit_law hp hk)
  refine ⟨q,?_,h⟩
  intro y
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective _ y
  exact ⟨_,h w⟩

include s in
theorem presented_classes (hp : p.Prime) {k : ℕ} (hk : d.n ≤ k) :
    (OrderClasses (B k p) p).Infinite := by
  obtain ⟨q,_,he⟩ := s.presented_surjection hp hk
  exact s.many_classes hp _ q he power_B

include s in
theorem infinite_B (hp : p.Prime) {k : ℕ} (hk : d.n ≤ k) : Infinite (B k p) := by
  constructor
  intro h
  exact s.presented_classes hp hk ((Set.toFinite _).image _)

include s in
theorem main_reduction (hp : p.Prime) {k : ℕ} (hk : d.n ≤ k) (hw : WilsonFG k) :
    Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧
      (OrderClasses (B k p) p).Infinite ∧ SimpleSection (B k p) k p := by
  have hi := s.infinite_B hp hk
  exact ⟨hi,exact_exponent hp power_B,s.presented_classes hp hk,
    simple_section _ hp power_B (law_B k p) hw⟩

end Tower

theorem star_torsion_free
    (towers : ∀ p : ℕ, p.Prime → 2^star < p → ∃ d : Scales, d.n ≤ star ∧ Nonempty (Tower d p)) :
    ∃ (G : Type) (_ : Group G) (z : Bool → G), closure (Set.range z) = ⊤ ∧
      TorsionFree G ∧ Law star G ∧ ¬ LocallyNilpotent G := by
  apply torsion_free_reduction (P := 2^star)
  intro p hp h
  obtain ⟨d,hd,⟨s⟩⟩ := towers p hp h
  exact s.infinite_B hp hd

end Engel
