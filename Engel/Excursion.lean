module

public import Engel.Marked
public import Engel.LocalLifts

@[expose] public section

/-! Carry all generators with one conjugator. Inside an apex ball the
marking is stored in the stabilizer upstairs. At exit the short lifts
and their pairwise products pass the finite-order test. -/
namespace Engel.Exterior
open Subgroup

variable {Y Z : Stage} {s U D : ℝ} {f : Y.G →* Z.G} (C : Exterior Y Z f s U)

structure Apices where
  nodes : Set Z.X
  R : ℝ
  positive : 0 < R
  outside_iff : ∀ x, C.exterior x ↔ ∀ v : nodes, R ≤ dist x v.val
  apart : ∀ v w : nodes, v ≠ w → 2*R + 20*s ≤ dist v.val w.val
  short : ∀ u v : C.V, dist (C.project u) (C.project v) ≤ dist u v
  top : nodes → C.V
  projects : ∀ v, C.project (top v) = v.val
  approx : ∀ (v : nodes) (x : Z.X), ∃ w, C.project w = x ∧
    dist w (top v) ≤ dist x v.val + s
  E : nodes → Subgroup Y.G
  separate : ∀ v g, g ∉ E v → 2*R + 20*s ≤ dist (top v) (g • top v)
  local_lifts : ∀ v, LocalLifts f (E v)
  gap : ∀ v g, g ∈ E v → LocalOld f (E v) {f g} → ¬ IsOfFinOrder g →
    ∀ u, 2*U < Y.disp g u

def MarkAt (A : Set Y.G) (w : C.V) : Prop :=
  ∃ t : Y.G, ∀ x ∈ A, f (t*x*t⁻¹) = f x ∧ dist w ((t*x*t⁻¹) • w) ≤ 8*s

def Stored (A : Set Y.G) (L : Subgroup Y.G) (f : Y.G →* Z.G) : Prop :=
  ∃ t : Y.G, ∀ x ∈ A, f (t*x*t⁻¹) = f x ∧ t*x*t⁻¹ ∈ L

variable {C} {A : Set Y.G} {u w : C.V} {L : Subgroup Y.G}

theorem MarkAt.fiber_move (m : C.MarkAt A u) (e : C.project u = C.project w) :
    C.MarkAt A w := by
  obtain ⟨k,hk,rfl⟩ := C.fiber _ _ e
  obtain ⟨t,ht⟩ := m
  refine ⟨k*t,fun x hx => ?_⟩
  rw [show k*t*x*(k*t)⁻¹ = k*(t*x*t⁻¹)*k⁻¹ by group]
  constructor
  · simp only [map_mul,map_inv,hk,inv_one,one_mul,mul_one]
    simpa only [map_mul,map_inv] using (ht x hx).1
  rw [mul_smul,inv_smul_smul,mul_smul,C.iso]
  exact (ht x hx).2

theorem MarkAt.near (hs : 0 < s) (m : C.MarkAt A u)
    (he : C.exterior (C.project u)) (hw : C.exterior (C.project w))
    (h : dist (C.project u) (C.project w) ≤ s)
    (good : ∀ x ∈ A, Z.disp (f x) (C.project w) ≤ 8*s) : C.MarkAt A w := by
  obtain ⟨b,hb,eb⟩ := C.ball u he (C.project w) (by linarith)
  refine MarkAt.fiber_move (u := b) ?_ hb
  obtain ⟨t,ht⟩ := m
  refine ⟨t,fun x hx => ⟨(ht x hx).1,?_⟩⟩
  let g := t*x*t⁻¹
  have h₁ : Z.disp (f g) (C.project b) ≤ 8*s := by rw [hb,(ht x hx).1]; exact good x hx
  have h₂ : dist u (g • u) ≤ 8*s := (ht x hx).2
  apply le_trans (C.unique hs b (by rwa [hb]) g h₁ ?_).le h₁
  linarith [dist_triangle b u (g • b), dist_triangle u (g • u) (g • b), C.iso g u b,dist_comm b u]

theorem Stored.subgroup (m : Stored A L f) (fin : Finite (closure A)) :
    ∃ (t : Y.G) (B : Subgroup Y.G), B ≤ L ∧ Finite B ∧
      ∀ x ∈ A, t*x*t⁻¹ ∈ B ∧ f (t*x*t⁻¹) = f x := by
  obtain ⟨t,ht⟩ := m
  let φ := (MulAut.conj t).toMonoidHom
  refine ⟨t,(closure A).map φ,map_le_iff_le_comap.mpr ((closure_le _).mpr ?_),
    ((Set.finite_coe_iff.mp fin).image φ).to_subtype,
    fun x hx => ⟨mem_map_of_mem φ (subset_closure hx),(ht x hx).1⟩⟩
  exact fun x hx => (ht x hx).2

theorem Stored.local_old (m : Stored A L f) (fin : Finite (closure A)) :
    LocalOld f L (f '' A) := by
  obtain ⟨t,B,le,hb,h⟩ := m.subgroup fin
  refine ⟨B,le,hb,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h x hx⟩

namespace Apices
variable (P : C.Apices)

theorem chart (hs : 0 < s) (v : P.nodes) (z : Z.X) (h : dist z v.val ≤ P.R + s) :
    ∃ w : C.V, C.project w = z ∧ ∀ g, dist w (g • w) ≤ 8*s → g ∈ P.E v := by
  obtain ⟨w,rfl,hw⟩ := P.approx v z
  refine ⟨w,rfl,fun g hg => ?_⟩
  by_contra hn
  linarith [P.separate v g hn,dist_triangle (P.top v) w (g • P.top v),
    dist_triangle w (g • w) (g • P.top v),C.iso g w (P.top v),dist_comm w (P.top v)]

theorem enter (hs : 0 < s) (v : P.nodes) (m : C.MarkAt A u)
    (h : dist (C.project u) v.val ≤ P.R + s) : Stored A (P.E v) f := by
  obtain ⟨w,hw,he⟩ := P.chart hs v _ h
  obtain ⟨t,ht⟩ := m.fiber_move hw.symm
  exact ⟨t,fun x hx => ⟨(ht x hx).1,he _ (ht x hx).2⟩⟩

theorem leave (hs : 0 < s) (v : P.nodes) (fin : Finite (closure A))
    (m : Stored A (P.E v) f) (ext : C.exterior (C.project u))
    (h : dist (C.project u) v.val ≤ P.R + s)
    (good : ∀ x ∈ A, Z.disp (f x) (C.project u) ≤ 8*s) : C.MarkAt A u := by
  obtain ⟨w,hw,he⟩ := P.chart hs v _ h
  refine MarkAt.fiber_move (u := w) ?_ hw
  rw [← hw] at ext good
  obtain ⟨t,B,sub,hb,ht⟩ := m.subgroup fin
  choose l hl dl using fun x : A => C.small w ext _ (good _ x.property)
  have low (x : A) : dist w (l x • w) ≤ 8*s := (dl x).trans_le (good _ x.property)
  have mem (x : A) : l x ∈ P.E v := he _ (low x)
  have old (x : A) : f (l x) ∈ B.map f :=
    ⟨_,(ht _ x.property).1,(ht _ x.property).2.trans (hl x).symm⟩
  obtain ⟨z,hz⟩ := C.radial w ext
  have bound (x : A) : Y.disp (l x) z ≤ U := hz _ (low x)
  have test (g : Y.G) (hg : g ∈ P.E v) (o : f g ∈ B.map f)
      (b : Y.disp g z ≤ 2*U) : IsOfFinOrder g :=
    by_contra fun hn => b.not_gt (P.gap v g hg ⟨B,sub,hb,Set.singleton_subset_iff.mpr o⟩ hn z)
  have le : closure (Set.range l) ≤ P.E v :=
    (closure_le _).mpr (Set.range_subset_iff.mpr mem)
  have hf : Finite (closure (Set.range l)) := by
    apply (P.local_lifts v).turns _ (Set.range_subset_iff.mpr mem)
    · rintro _ ⟨x,rfl⟩
      exact test _ (mem x) (old x) (by linarith [bound x,show 0 ≤ Y.disp (l x) z from dist_nonneg])
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact test _ (mul_mem (mem x) (mem y)) (by rw [map_mul]; exact mul_mem (old x) (old y))
      (by linarith [Y.disp_mul (l x) (l y) z,bound x,bound y])
  obtain ⟨g,hg⟩ := (P.local_lifts v).marks _ _ sub le hb hf
  refine ⟨g*t,fun x hx => ?_⟩
  let a : A := ⟨x,hx⟩
  rw [show g*t*x*(g*t)⁻¹ = g*(t*x*t⁻¹)*g⁻¹ by group,
    hg _ (ht x hx).1 _ (subset_closure (Set.mem_range_self a)) ((ht x hx).2.trans (hl a).symm)]
  exact ⟨hl a,low a⟩

end Apices
end Engel.Exterior
