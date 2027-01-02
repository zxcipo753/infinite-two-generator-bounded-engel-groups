module

public import Engel.Initial
public import Engel.Sharp

@[expose] public section

/-! Section 11. The two relations are imposed at the first step.
No creation of torsion is required at that step. -/
namespace Engel
open Filter Subgroup

structure MarkedSequence (d : Scales) (p b : ℕ) extends Sequence d where
  π : ∀ i, Words →* (Y i).G
  onto : ∀ i, Function.Surjective (π i)
  commute : ∀ i w, f i (π i w) = π (i+1) w
  infinite : ∀ i, Infinite (Y i).G
  torsion : ∀ i (a : (Y i).G), IsOfFinOrder a → a^p = 1
  half : ∀ w i, (Y (i+1)).disp (π (i+1) w) (Y (i+1)).base ≤
    (Y i).disp (π i w) (Y i).base / 2
  first : ∀ j : Bool, π 1 (initial j b) = 1

namespace MarkedSequence
variable {d : Scales} {p b k : ℕ} (s : MarkedSequence d p b)

abbrev kernel := eventualKernel s.π
abbrev Limit := Words ⧸ s.kernel

theorem persists {i j : ℕ} {w : Words} (h : s.π i w = 1) (hij : i ≤ j) :
    s.π j w = 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [← s.commute,ih,map_one]

theorem limit_relations (j : Bool) : QuotientGroup.mk' s.kernel (initial j b) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (eventually_atTop.mpr ⟨1,fun _ => s.persists (s.first j)⟩)

theorem perfect : Group.IsPerfect s.Limit :=
  initial_perfect _ (QuotientGroup.mk'_surjective _) s.limit_relations

theorem infinite_limit : Infinite s.Limit := by
  constructor
  intro h
  obtain ⟨i,hi⟩ := (finite_collapse s.π s.onto (QuotientGroup.mk' s.kernel)
    (QuotientGroup.mk'_surjective _) (fun _ e => (QuotientGroup.eq_one_iff _).mp e)).exists
  exact (s.infinite i).not_finite hi

theorem eventually_power (w : Words) : ∀ᶠ i in atTop, (s.π i w)^p = 1 :=
  (s.toSequence.eventual_laws s.π s.commute s.torsion s.half le_rfl).1 w

theorem limit_power (x : s.Limit) : x^p = 1 := by
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective s.kernel x
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ((s.eventually_power w).mono fun i hi =>
    by rw [map_pow,hi])

theorem limit_law (hk : d.index ≤ k) : Law k s.Limit := by
  apply (law_iff k).mpr
  intro a b
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective s.kernel a
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective s.kernel b
  rw [← map_W,← mul_inv_eq_one,← map_inv,← map_mul]
  have he := (s.toSequence.eventual_laws s.π s.commute s.torsion s.half hk).2 a b
  exact (QuotientGroup.eq_one_iff _).mpr (he.mono fun i hi => by
    rw [map_mul,map_W,map_inv,hi,mul_inv_cancel])

theorem presented_surjection (hk : d.index ≤ k) :
    ∃ q : B k p →* s.Limit, Function.Surjective q ∧
      ∀ w, q (PresentedGroup.mk _ w) = QuotientGroup.mk' s.kernel w := by
  obtain ⟨q,h⟩ := descend (QuotientGroup.mk' s.kernel) s.limit_power (s.limit_law hk)
  refine ⟨q,?_,h⟩
  intro y
  obtain ⟨w,rfl⟩ := QuotientGroup.mk'_surjective _ y
  exact ⟨_,h w⟩

include s in
theorem infinite_presented (hk : d.index ≤ k) : Infinite (B k p) := by
  obtain ⟨q,hq,_⟩ := s.presented_surjection hk
  exact ⟨fun _ => s.infinite_limit.not_finite (Finite.of_surjective q hq)⟩

include s in
theorem simple (hp : p.Prime) (hk : d.index ≤ k) :
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = p := by
  obtain ⟨q,hq,_⟩ := s.presented_surjection hk
  have := s.infinite_limit
  have := s.perfect
  exact whole_simple hp q hq

include s in
theorem same_simple (hp : p.Prime) (hk : d.index ≤ k) (hw : WilsonFG k) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  have hr := residual_index hp power_B (law_B k p) hw
  obtain ⟨S,g,q,hq,z,inf,hs,na,perf,law,ex⟩ := s.simple hp hk
  exact ⟨hr,S,g,q,hq,residual_onto hp (push_power q hq power_B) q hq,z,inf,hs,na,law,ex⟩

/-- Additional hypotheses for distinguishing classes. The transition from
the free group to the perfect group is excluded from the creation test. -/
structure Later : Prop where
  outside_power_law : ∀ i, ∃ a : (s.Y i).G, a^p ≠ 1
  reflect : ∀ i (a b : (s.Y i).G), a^p = 1 → b^p = 1 →
    IsConj (s.f i a) (s.f i b) → IsConj a b
  new_element : ∀ i, 0 < i → ∀ a : (s.Y i).G, a^p ≠ 1 → (s.f i a)^p = 1 →
    ∃ b : (s.Y (i+1)).G, b^p = 1 ∧ ∀ x : (s.Y i).G, x^p = 1 → ¬ IsConj (s.f i x) b

def birth (i : ℕ) (w : Words) : Prop :=
  (s.π (i+1) w)^p = 1 ∧ ∀ x : (s.Y i).G, x^p = 1 → ¬ IsConj (s.f i x) (s.π (i+1) w)

theorem many_births (hL : s.Later) : Set.Infinite {i | ∃ w, s.birth i w} := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨a,ha⟩ := hL.outside_power_law (N+1)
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
    obtain ⟨b,hb,hnew⟩ := hL.new_element j (by omega) _ h hp
    obtain ⟨v,rfl⟩ := s.onto _ b
    exact (not_le.mpr hj) (hn j ⟨v,hb,hnew⟩)

theorem persists_power {w : Words} {i j : ℕ} (hx : (s.π i w)^p = 1) (hij : i ≤ j) :
    (s.π j w)^p = 1 := by
  rw [← map_pow] at hx ⊢
  exact s.persists hx hij

theorem reflect_later (hL : s.Later) {w v : Words} {i j : ℕ} (hw : (s.π i w)^p = 1)
    (hv : (s.π i v)^p = 1) (hij : i ≤ j) (hc : IsConj (s.π j w) (s.π j v)) :
    IsConj (s.π i w) (s.π i v) := by
  induction j, hij using Nat.le_induction with
  | base => exact hc
  | succ j hj ih =>
    apply ih
    apply hL.reflect j _ _ (s.persists_power hw hj) (s.persists_power hv hj)
    rwa [s.commute,s.commute]

theorem reflect_limit (hL : s.Later) {w v : Words} {i : ℕ} (hw : (s.π i w)^p = 1)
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
  exact s.reflect_later hL hw hv hj (isConj_iff.mpr ⟨_,h⟩)

theorem many_classes (hL : s.Later) (hp : p.Prime) {G : Type} [Group G]
    (φ : Words →* G) (q : G →* s.Limit) (he : ∀ w, q (φ w) = QuotientGroup.mk' s.kernel w)
    (powG : ∀ x : G, x^p = 1) : (OrderClasses G p).Infinite := by
  let I := {i | ∃ w, s.birth i w}
  have : Infinite I := Set.infinite_coe_iff.mpr (s.many_births hL)
  choose w hw using (fun i : I => i.property)
  let cls (i : I) := ConjClasses.mk (φ (w i))
  have lift {i j : I} (hc : cls i = cls j) :
      IsConj (QuotientGroup.mk' s.kernel (w i)) (QuotientGroup.mk' s.kernel (w j)) := by
    obtain ⟨u,hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
    exact isConj_iff.mpr ⟨q u,by rw [← he,← he,← map_inv,← map_mul,← map_mul,hu]⟩
  have sep (i j : I) (h : i.val < j.val) : cls i ≠ cls j := by
    intro hc
    have h₁ := s.persists_power (hw i).1 (show i.val+1 ≤ j.val from h)
    have h₂ := s.reflect_limit hL (s.persists_power h₁ (Nat.le_succ _)) (hw j).1 (lift hc)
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
  have hh := s.reflect_limit hL (w := 1) (by rw [map_one,one_pow]) hv hc
  exact (hw i).2 1 (one_pow p) (by rw [map_one]; rwa [map_one] at hh)

theorem presented_classes (hL : s.Later) (hp : p.Prime) (hk : d.index ≤ k) :
    (OrderClasses (B k p) p).Infinite := by
  obtain ⟨q,_,he⟩ := s.presented_surjection hk
  exact s.many_classes hL hp _ q he power_B

theorem limit_classes (hL : s.Later) (hp : p.Prime) :
    (OrderClasses s.Limit p).Infinite :=
  s.many_classes hL hp (QuotientGroup.mk' s.kernel) (MonoidHom.id _) (fun _ => rfl) s.limit_power

end MarkedSequence
end Engel
