module

public import Engel.LongPoles
public import Engel.EndpointTheorem
public import Engel.ConjugateAction

@[expose] public section

namespace Engel.Factors
open Subgroup

variable {C : Type} [Group C] [DecidableEq C]

theorem cross_word {i : Bool} {a b : C} (ha : a ≠ 1) (hb : b ≠ 1) :
    CyclicWord (inc i a * inc (!i) b) ∧ len (inc i a * inc (!i) b) = 2 := by
  have t : first (inc (!i) b) ≠ some i := by rw [(single_first hb _).2]; cases i <;> decide
  have h := prefix_len ha t
  have e : len (inc i a * inc (!i) b) = 2 := by rw [h.1,(single_first hb _).1]
  have nz : inc (!i) b ≠ 1 := by
    intro eq
    have r := (single_first hb (!i)).1
    rw [eq,len_one] at r; contradiction
  refine ⟨⟨e.ge,?_⟩,e⟩
  rw [h.2,last_tail ha t nz,← map_inv,(single_first (inv_ne_one.mpr hb) _).2]
  cases i <;> decide

omit [DecidableEq C] in
theorem finite_normal [Nontrivial C] (S : Subgroup (Star C)) [Finite S]
    (inv : ∀ g x, x ∈ S → g*x*g⁻¹ ∈ S) (x : Star C) (hx : x ∈ S) : x = 1 := by
  classical
  obtain ⟨g,i,h⟩ := finite_factor S
  have all (y : Star C) (hy : y ∈ S) : y ∈ (inc i).range := by
    simpa only [mul_inv_cancel_left,mul_assoc,mul_inv_cancel,inv_mul_cancel,mul_one,inv_inv] using
      h _ (inv g⁻¹ y hy)
  obtain ⟨a,rfl⟩ := all x hx
  by_cases ha : a = 1
  · rw [ha,map_one]
  obtain ⟨b,hb⟩ := exists_ne (1 : C)
  obtain ⟨z,eq⟩ := all _ (inv (inc (!i) b) _ hx)
  rw [← map_inv,mul_assoc] at eq
  have t := (cross_word (i := i) ha (inv_ne_one.mpr hb)).2
  have k := prefix_len (i := i) ha (y := inc (!i) b⁻¹)
    (by rw [(single_first (inv_ne_one.mpr hb) _).2]; cases i <;> decide)
  have l := (prefix_len (i := !i) hb (y := inc i a * inc (!i) b⁻¹)
    (by rw [k.2]; cases i <;> decide)).1
  rw [← eq,t] at l
  by_cases hz : z = 1
  · rw [hz,map_one,len_one] at l; contradiction
  rw [(single_first hz _).1] at l; contradiction

end Engel.Factors

namespace Engel.Stage
open Subgroup Factors NC Bounds

variable {Y : Stage} {D ρ d R t : ℝ} {σ : Size} {K : Subgroup Y.G}

theorem conj_image {G H : Type} [Group G] [Group H] (f : G →* H)
    {x y : G} (co : IsConj x y) : IsConj (f x) (f y) := by
  obtain ⟨g,e⟩ := isConj_iff.mp co
  exact isConj_iff.mpr ⟨f g,by rw [← e,map_mul,map_mul,map_inv]⟩

namespace TwoPoles
variable (P : TwoPoles Y (Cp σ) D ρ d R)
include P

theorem reduce {w : PairFree σ} (st : Y.Stable (P.f w) t) (pos : 0 < t) :
    ∃ z : PairFree σ, IsConj w z ∧ CyclicWord z := by
  have inf := stable_infinite st pos
  have ne : w ≠ 1 := by rintro rfl; simp at inf
  rcases cyclic_reduction w ne with ⟨b,a,_,co⟩|h
  · have fin := (cyclic_variety σ).2.2 a
    have e : IsOfFinOrder (P.f (inc b a)) := isOfFinOrder_iff_pow_eq_one.mpr
      ⟨σ.p,σ.prime.pos,by rw [← map_pow,← map_pow,fin,map_one,map_one]⟩
    exact (inf (torsion_conj (Y := Y) e (conj_image P.f co.symm))).elim
  exact h

theorem bounds : 2*(d-R) ≤ Y.systole P.f.range ∧ Y.systole P.f.range ≤ 2*(d+R) := by
  apply systole_bounds P.gap
  · rintro t ⟨pos,_,⟨w,rfl⟩,st⟩
    obtain ⟨z,co,h⟩ := P.reduce st pos
    exact ⟨_,h.1,(P.speed h (stable_conjugate st (conj_image P.f co))).1⟩
  obtain ⟨a,ha⟩ := exists_ne (1 : Cp σ)
  obtain ⟨cyc,len⟩ := cross_word (i := false) ha ha
  obtain ⟨t,pos,st⟩ := P.positive cyc
  have hi := (P.speed cyc st).2
  rw [len,Nat.cast_ofNat] at hi
  exact ⟨t,⟨pos,_,⟨_,rfl⟩,st⟩,hi⟩

theorem disjoint [Finite K] (norm : P.f.range ≤ normalizer (K : Set Y.G))
    (w : PairFree σ) (hw : P.f w ∈ K) : w = 1 := by
  let S := K.comap P.f
  have : Finite S := Finite.of_injective (fun w : S => (⟨P.f w,w.property⟩ : K))
    (fun _ _ e => Subtype.ext (P.injective (congrArg Subtype.val e)))
  apply finite_normal S _ w hw
  intro g z hz
  rw [show S = K.comap P.f from rfl,mem_comap,map_mul,map_mul,map_inv]
  exact (mem_normalizer_iff.mp (norm (show P.f g ∈ P.f.range from ⟨g,rfl⟩)) _).mp hz

end TwoPoles

variable {u : ℕ} {a b : Y.G} {x y l r : Y.X}

def edgeKernel (Y : Stage) (u : ℕ) (a b : Y.G) (l r : Y.X) :=
  prefixTest (Y.testGroup l r (10^15)) a b (m u-1)

namespace Bridge
variable (h : Y.Bridge u a b x y l r) (geo : Geometry Y) (ret : Y.PairData u σ)
include h geo ret

theorem kernel_finite : Finite (Y.edgeKernel u a b l r) := by
  have f := h.finite geo ret
  have le : Y.edgeKernel u a b l r ≤ Y.testGroup l r (10^15) :=
    (test_anti _ _ _ (Nat.zero_le _)).trans (by rw [prefixTest]; exact inf_le_left)
  exact Finite.of_injective _ (inclusion_injective le)

omit h geo ret in
theorem span_le {N : Subgroup Y.G} {g w : Y.G} (a : g ∈ N) (b : w ∈ N) :
    closure ({g,w} : Set Y.G) ≤ N := by
  rw [closure_le]
  rintro _ (rfl|rfl)
  · exact a
  exact b

omit h geo ret in
theorem kernel_actions (hist : History σ.c σ.p Y.G) (F : Subgroup Y.G) [Finite F]
    (a b : Y.G) (n : ℕ) (hn : 3*σ.c ≤ n-1) :
    let K := prefixTest F a b (n-1)
    a ∈ normalizer (K : Set Y.G) ∧
    Y.pairSpan n a b ≤ normalizer (K : Set Y.G) ∧
    (∀ t ∈ K, Engel.right t (W a b (n-1)) = Engel.right t a) ∧
    (∀ t ∈ K, W a b n*t*(W a b n)⁻¹ = a*t*a⁻¹) := by
  obtain ⟨_,p,q⟩ := saturation hist σ.two F a b (n-1) hn
  have j := q n (by omega)
  exact ⟨p,span_le p j.1,(q (n-1) (by omega)).2,forward_action j.1 j.2⟩

theorem normalizes (cls : σ.c = c u) :
    (h.poles geo ret).f.range ≤ normalizer (Y.edgeKernel u a b l r : Set Y.G) := by
  have := h.finite geo ret
  rw [h.pole_range geo ret,edgeKernel]
  exact (kernel_actions ret.history (Y.testGroup l r (10^15)) a b (m u)
    (by rw [cls]; unfold m; omega)).2.1

/-- Equation (18) for every positive length after an arbitrary finite
kernel factor. The integer is the normal-form length in the free product. -/
theorem syllable_length (cls : σ.c = c u) {w : PairFree σ} {g : Y.G}
    (factor : g*((h.poles geo ret).f w)⁻¹ ∈ Y.edgeKernel u a b l r)
    (st : Y.Stable g t) (pos : 0 < t) :
    ∃ z : PairFree σ, IsConj w z ∧ CyclicWord z ∧
    ∀ v : PairFree σ, IsConj w v → CyclicWord v →
      (len v:ℝ)*(nominal u x y-pairError u) ≤ t ∧ t ≤ (len v:ℝ)*(nominal u x y+pairError u) := by
  have := h.kernel_finite geo ret
  have sw := st.finite_factor factor (h.normalizes geo ret cls ⟨w,rfl⟩)
  obtain ⟨z,co,cyc⟩ := (h.poles geo ret).reduce sw pos
  exact ⟨z,co,cyc,fun _ eq ev => (h.poles geo ret).speed ev
    (stable_conjugate sw (conj_image _ eq))⟩

theorem pair_systole {E : Subgroup Y.G} (ext : Y.finiteExtension (Y.pairSpan (m u) a b) E) :
    (L u:ℝ) < Y.systole E ∧ 2*(nominal u x y-pairError u) ≤ Y.systole E ∧
      Y.systole E ≤ 2*(nominal u x y+pairError u) := by
  rw [(show Y.systole E = Y.systole (Y.pairSpan (m u) a b) from
    congrArg sInf ext.spectrum),← h.pole_range geo ret]
  exact ⟨(h.allowance geo).2.2.trans_le (h.poles geo ret).bounds.1,(h.poles geo ret).bounds⟩

end Bridge
end Engel.Stage
