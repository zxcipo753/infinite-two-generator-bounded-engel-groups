module

public import Engel.Exterior

@[expose] public section

namespace Engel.Exterior
open Subgroup

variable {Y Z : Stage} {s U D : ℝ} {f : Y.G →* Z.G}
variable (C : Exterior Y Z f s U)

/-- The singleton case of marked lifting at an exterior point.
It is only needed for the conjugacy conclusion at index zero. -/
def SingletonMark : Prop :=
  ∀ v : C.V, C.exterior (C.project v) → ∀ g h : Y.G, IsOfFinOrder g →
    f g = f h → dist v (h • v) ≤ 2*s → IsConj g h

def Center (A B : Y.G) (v : C.V) : Prop :=
  C.exterior (C.project v) ∧ dist v (A • v) ≤ 2*s ∧ dist v (B • v) ≤ 2*s ∧
    Z.disp (f A) (C.project v) ≤ 2*s ∧ Z.disp (f B) (C.project v) ≤ 2*s

theorem witness (hs : 0 < s) {a b : Z.G} (he : Z.energy a b ≤ s) :
    ∃ y, Z.disp a y ≤ 2*s ∧ Z.disp b y ≤ 2*s := by
  have h : Z.energy a b < 2*s := by linarith
  obtain ⟨_,⟨y,rfl⟩,e⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty_iff_nonempty.mpr (show Nonempty Z.X from ⟨Z.base⟩)) h
  exact ⟨y,max_le_iff.mp e.le⟩

theorem initial (hs : 0 < s) {a b : Z.G} (ne : ¬ Z.elementary a b)
    (he : Z.energy a b ≤ s) :
    ∃ A B, f A = a ∧ f B = b ∧ ∃ v, C.Center A B v := by
  obtain ⟨y,h₁,h₂⟩ := witness hs he
  obtain ⟨v,rfl⟩ := C.onto y
  have hv := C.outside ne (x := C.project v) (by linarith) (by linarith)
  obtain ⟨A,rfl,e⟩ := C.small v hv a (by linarith)
  obtain ⟨B,rfl,g⟩ := C.small v hv b (by linarith)
  exact ⟨A,B,rfl,rfl,v,hv,e.trans_le h₁,g.trans_le h₂,h₁,h₂⟩

theorem successor (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (hd : D ≤ s)
    {A B : Y.G} {v : C.V} (center : C.Center A B v)
    (ne : ¬ Z.elementary (f A) (f (B*A*B⁻¹))) (he : Z.energy (f A) (f (B*A*B⁻¹)) ≤ s) :
    ∃ w, C.Center A (B*A*B⁻¹) w := by
  obtain ⟨y,h₁,h₂⟩ := witness hs he
  obtain ⟨_,a,b,c,d⟩ := center
  have triple : dist v ((B*A*B⁻¹) • v) ≤ 6*s := by
    rw [mul_smul,mul_smul]
    have eq : dist v (B⁻¹ • v) = dist v (B • v) := by
      rw [← C.iso B v (B⁻¹ • v),smul_inv_smul,dist_comm]
    linarith [dist_triangle v (B • v) (B • A • B⁻¹ • v),C.iso B v (A • B⁻¹ • v),
      dist_triangle v (A • v) (A • B⁻¹ • v),C.iso A v (B⁻¹ • v)]
  have t : Z.disp (f (B*A*B⁻¹)) (C.project v) ≤ 6*s := by
    rw [map_mul,map_mul,map_inv]
    linarith [Z.disp_mul (f B*f A) (f B)⁻¹ (C.project v),Z.disp_mul (f B) (f A) (C.project v),
      Z.disp_inv (f B) (C.project v)]
  have good (z : Z.X) (e : dist (C.project v) z + dist z y = dist (C.project v) y) :
      C.exterior z ∧ Z.disp (f A) z ≤ 8*s ∧ Z.disp (f (B*A*B⁻¹)) z ≤ 8*s := by
    have a' : Z.disp (f A) z ≤ 8*s := by linarith [Stage.segment_move hyp _ _ _ _ e c h₁]
    have b' : Z.disp (f (B*A*B⁻¹)) z ≤ 8*s := by
      linarith [Stage.segment_move hyp _ _ _ _ e t (h₂.trans (by linarith))]
    exact ⟨C.outside ne a' b',a',b'⟩
  obtain ⟨w,rfl,hw,hw'⟩ := C.along hs seg A (B*A*B⁻¹) v y (by linarith) (by linarith) good
  exact ⟨w,C.outside ne (x := C.project w) (by linarith) (by linarith),
    hw.trans_le h₁,hw'.trans_le h₂,h₁,h₂⟩

include C in
theorem centers (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (hd : D ≤ s)
    (a b : Z.G) (k : ℕ)
    (h : ∀ i ≤ k, ¬ Z.elementary a (W a b i) ∧ Z.energy a (W a b i) ≤ s) :
    ∃ A B, f A = a ∧ f B = b ∧ ∀ i ≤ k, ∃ v, C.Center A (W A B i) v := by
  obtain ⟨A,B,rfl,rfl,v,hv⟩ := C.initial hs (h 0 (Nat.zero_le _)).1 (h 0 (Nat.zero_le _)).2
  refine ⟨A,B,rfl,rfl,?_⟩
  intro i hi
  induction i with
  | zero => exact ⟨v,hv⟩
  | succ i ih =>
    obtain ⟨w,hw⟩ := ih (by omega)
    have e := h _ hi
    rw [← map_W,W] at e
    exact C.successor hs seg hyp hd hw e.1 e.2

/-- Lemma 6.3 for arbitrary starting pairs. The recurrence is retained
as an equality in the original group, including all marked indices. -/
theorem string_lift (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (hd : D ≤ s)
    (mark : C.SingletonMark) (a b : Z.G) (k : ℕ)
    (h : ∀ i ≤ k, ¬ Z.elementary a (W a b i) ∧ Z.energy a (W a b i) ≤ s) :
    ∃ A B, f A = a ∧ f B = b ∧ (IsOfFinOrder A → IsConj a b → IsConj A B) ∧
      ∀ i ≤ k, f (W A B i) = W a b i ∧ Y.energy A (W A B i) ≤ U := by
  obtain ⟨A,B,rfl,rfl,p⟩ := C.centers hs seg hyp hd a b k h
  refine ⟨A,B,rfl,rfl,?_,?_⟩
  · intro hA hc
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    obtain ⟨u,rfl⟩ := C.epi g
    obtain ⟨v,hv,_,hb,_⟩ := p 0 (Nat.zero_le _)
    have hc' : IsConj A (u*A*u⁻¹) := isConj_iff.mpr ⟨u,rfl⟩
    exact hc'.trans (mark v hv _ B (Stage.torsion_conj hA hc')
      (by rw [map_mul,map_mul,map_inv,hg]) hb)
  intro i hi
  obtain ⟨v,hv,ha,hb,_⟩ := p i hi
  obtain ⟨x,hx⟩ := C.radial v hv
  exact ⟨map_W _ _ _ _,(Y.energy_le _ _ x).trans
    (max_le (hx _ (ha.trans (by linarith))) (hx _ (hb.trans (by linarith))))⟩

theorem passage {d : Scales} (chart : Exterior Y Z f d.s d.U)
    (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (hd : D ≤ d.s)
    (mark : chart.SingletonMark)
    (fill : ∀ a b, IsOfFinOrder a → IsOfFinOrder b → d.ell ≤ Y.energy a b →
      Y.energy a b ≤ 3*d.ell → ∃ F : Subgroup Z.G, Finite F ∧ f a ∈ F ∧ f (W a b d.m) ∈ F ∧
        (⊤ : Subgroup F).lowerCentralSeries d.c = ⊥)
    (long : ∀ a, ¬ IsOfFinOrder (f a) → ∃ t, d.s/100 ≤ t ∧ Y.Stable a t) :
    Passage d Y Z f where
  filling := fill
  preimage := long
  lifting := by
    intro a b k hc h
    obtain ⟨A,B,ha,hb,m,e⟩ := chart.string_lift d.pos seg hyp hd mark a b k h
    exact ⟨A,B,ha,hb,fun hf => m hf hc,fun i hi => (e i hi).2⟩

end Engel.Exterior
