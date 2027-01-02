module

public import Engel.Excursion

@[expose] public section

namespace Engel.Exterior.Apices
open Subgroup

variable {Y Z : Stage} {s U D : ℝ} {f : Y.G →* Z.G} {C : Exterior Y Z f s U}
    (P : C.Apices) {A : Set Y.G} {x y : Z.X}

def Carries (A : Set Y.G) (x : Z.X) : Prop :=
  (C.exterior x → ∀ u : C.V, C.project u = x → C.MarkAt A u) ∧
    ∀ v : P.nodes, dist x v.val < P.R → Stored A (P.E v) f

theorem interior_node (hn : ¬ C.exterior x) : ∃ v : P.nodes, dist x v.val < P.R := by
  rw [P.outside_iff] at hn
  push Not at hn
  exact hn

theorem start (hs : 0 < s) (u : C.V) (e : C.exterior (C.project u))
    (small : ∀ a ∈ A, dist u (a • u) ≤ 2*s) : P.Carries A (C.project u) := by
  have m : C.MarkAt A u := ⟨1,fun a ha => by simp; linarith [small a ha]⟩
  exact ⟨fun _ _ he => m.fiber_move he.symm,
    fun v h => False.elim (h.not_ge ((P.outside_iff _).mp e v))⟩

/-- One subdivision step. Two sampled interior points within s lie
in the same ball. A change of status takes place within s of its rim. -/
theorem advance (hs : 0 < s) (fin : Finite (closure A)) (m : P.Carries A x)
    (h : dist x y ≤ s) (good : ∀ a ∈ A, Z.disp (f a) y ≤ 8*s) : P.Carries A y := by
  by_cases ext : C.exterior x
  · obtain ⟨u,rfl⟩ := C.onto x
    have mu := m.1 ext u rfl
    constructor
    · rintro ew w rfl
      exact mu.near hs ext ew h good
    intro v hv
    exact P.enter hs v mu (by linarith [dist_triangle (C.project u) y v.val])
  obtain ⟨v,hv⟩ := P.interior_node ext
  have store := m.2 v hv
  constructor
  · rintro ew w rfl
    exact P.leave hs v fin store ew (by
      linarith [dist_triangle (C.project w) x v.val,dist_comm x (C.project w)]) good
  intro z hz
  have he : v = z := by
    by_contra hn
    linarith [P.apart v z hn,dist_triangle v.val x z.val,dist_triangle x y z.val,
      dist_comm x v.val]
  rwa [← he]

/-- All changes of chart, with a finite number of steps even if a
geodesic touches the same sphere infinitely often. -/
theorem follow (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : 2*D ≤ 3*s) (centers : C.Centers) (fin : Finite (closure A))
    (small : ∀ a ∈ A, Z.disp (f a) y ≤ 5*s) : P.Carries A y := by
  obtain ⟨u,hu,low⟩ := centers _ fin
  let o := C.project u
  have start' : P.Carries A o := P.start hs u hu (fun _ ha => low _ (subset_closure ha))
  have good (z : Z.X) (hz : dist o z + dist z y = dist o y) (a : Y.G) (ha : a ∈ A) :
      Z.disp (f a) z ≤ 8*s := by
    have he : Z.disp (f a) o ≤ 5*s := by
      have k := P.short u (a • u)
      rw [C.equiv] at k
      exact k.trans ((low _ (subset_closure ha)).trans (by linarith))
    linarith [Stage.segment_move hyp (f a) o y z hz he (small a ha)]
  obtain ⟨n,hn⟩ := exists_nat_gt (dist o y / s)
  suffices aux : ∀ m : ℕ, ∀ z, dist o z + dist z y = dist o y →
      dist z y ≤ m*s → P.Carries A z → P.Carries A y from
    aux n o (by simp) ((div_lt_iff₀ hs).mp hn).le start'
  intro m
  induction m with
  | zero =>
    intro z _ he hm
    simp only [Nat.cast_zero,zero_mul] at he
    rwa [← dist_eq_zero.mp (le_antisymm he dist_nonneg)]
  | succ m ih =>
    intro z hz he hm
    let r := min s (dist z y)
    obtain ⟨w,_,hw,hw'⟩ := seg z y r (le_min hs.le dist_nonneg) (min_le_right _ _)
    have e : dist o w + dist w y = dist o y := by
      linarith [dist_triangle o w y,dist_triangle o z w]
    apply ih w e _ (P.advance hs fin hm (hw.trans_le (min_le_left _ _)) (good w e))
    rw [hw']
    rw [Nat.cast_succ] at he
    unfold r
    rcases le_total s (dist z y) with h|h
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h,sub_self]
    positivity

/-- Oldness of any subset of an apex stabilizer can be tested entirely
in the specified local chart. -/
theorem old_at_node (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : 2*D ≤ 3*s) (centers : C.Centers) (v : P.nodes) (T : Set Z.G)
    (fixes : ∀ t ∈ T, t • v.val = v.val) : Old f T ↔ LocalOld f (P.E v) T := by
  constructor
  · rintro ⟨B,hb,sub⟩
    let A := {x : Y.G | x ∈ B ∧ f x ∈ T}
    have le : closure A ≤ B := (closure_le _).mpr (fun _ h => h.1)
    have fin : Finite (closure A) := Finite.of_injective _ (inclusion_injective le)
    have low : ∀ x ∈ A, Z.disp (f x) v.val ≤ 5*s := by
      intro x hx
      rw [Stage.disp,fixes _ hx.2,dist_self]
      positivity
    have mark := (P.follow hs seg hyp hd centers fin low).2 v (by rw [dist_self]; exact P.positive)
    obtain ⟨H,hH,k,e⟩ := mark.local_old fin
    refine ⟨H,hH,k,fun t ht => e ?_⟩
    obtain ⟨x,hx,rfl⟩ := sub ht
    exact ⟨x,⟨hx,ht⟩,rfl⟩
  rintro ⟨B,_,hb,sub⟩
  exact ⟨B,hb,sub⟩

include P in
theorem generators (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : 2*D ≤ 3*s) (centers : C.Centers) (fin : Finite (closure A))
    (u : C.V) (ext : C.exterior (C.project u)) (low : ∀ a ∈ A, Z.disp (f a) (C.project u) ≤ 5*s)
    (l : A → Y.G) (hl : ∀ a, f (l a) = f a.val) (dl : ∀ a, dist u (l a • u) ≤ 8*s) :
    Finite (closure (Set.range l)) ∧ ∃ t : Y.G, ∀ a : A, t*a.val*t⁻¹ = l a := by
  obtain ⟨t,ht⟩ := (P.follow hs seg hyp hd centers fin low).1 ext u rfl
  have eq (a : A) : t*a.val*t⁻¹ = l a := by
    let g := t*a.val*t⁻¹
    obtain ⟨e,b⟩ := ht _ a.property
    by_contra hn
    have sep := C.separation u ext (g⁻¹*l a)
      (by rw [map_mul,map_inv,hl,e,inv_mul_cancel]) (fun h => hn (inv_mul_eq_one.mp h))
    rw [← C.iso g,← mul_smul,mul_inv_cancel_left] at sep
    change dist u (g • u) ≤ 8*s at b
    linarith [dist_triangle (g • u) u (l a • u),dist_comm u (g • u),dl a]
  let φ := (MulAut.conj t).toMonoidHom
  have : Finite ((closure A).map φ) := ((Set.finite_coe_iff.mp fin).image φ).to_subtype
  have le : closure (Set.range l) ≤ (closure A).map φ := by
    apply (closure_le _).mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨_,subset_closure a.property,eq a⟩
  exact ⟨Finite.of_injective _ (inclusion_injective le),t,eq⟩

include P in
theorem small_mark (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : 2*D ≤ 3*s) (centers : C.Centers) : C.SmallMark := by
  intro u ext F hF
  let A := {x : Y.G | x ∈ F ∧ ∃ y, f x = f y ∧ dist u (y • u) ≤ 2*s}
  have le : closure A ≤ F := (closure_le _).mpr (fun _ h => h.1)
  have fin := Finite.of_injective _ (inclusion_injective le)
  have low (x : Y.G) (hx : x ∈ A) : Z.disp (f x) (C.project u) ≤ 5*s := by
    obtain ⟨_,y,e,h⟩ := hx
    rw [Stage.disp,e,← C.equiv]
    exact (P.short _ _).trans (by linarith)
  obtain ⟨t,ht⟩ := (P.follow hs seg hyp hd centers fin low).1 ext u rfl
  refine ⟨t,fun x hx y e h => ?_⟩
  obtain ⟨a,b⟩ := ht x ⟨hx,y,e,h⟩
  by_contra hn
  let g := t*x*t⁻¹
  have sep := C.separation u ext (g⁻¹*y)
    (by rw [map_mul,map_inv,a,e,inv_mul_cancel]) (fun eq => hn (inv_mul_eq_one.mp eq))
  rw [← C.iso g,← mul_smul,mul_inv_cancel_left] at sep
  change dist u (g • u) ≤ 8*s at b
  linarith [dist_triangle (g • u) u (y • u),dist_comm u (g • u)]

include P in
theorem lift_string (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (centers : C.Centers) (a b : Z.G) (k : ℕ)
    (h : ∀ i ≤ k, ¬ Z.elementary a (W a b i) ∧ Z.energy a (W a b i) ≤ s) :
    ∃ A B, f A = a ∧ f B = b ∧ (IsOfFinOrder A → IsConj a b → IsConj A B) ∧
      ∀ i ≤ k, f (W A B i) = W a b i ∧ Y.energy A (W A B i) ≤ U :=
  C.string_lift hs seg hyp hd (C.singleton (P.small_mark hs seg hyp (by linarith) centers)) a b k h

end Engel.Exterior.Apices
