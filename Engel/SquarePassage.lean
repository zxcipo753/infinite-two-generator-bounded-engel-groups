module

public import Engel.InteriorLift
public import Engel.WidthPassage
public import Engel.ConeStep

@[expose] public section

namespace Engel.ConeAction
open Subgroup NC
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    {r : Size}

/-- Equations (13) and (14). The choice of apex precedes the
quantifier over basepoints. -/
def SquareAlternative : Prop :=
  ∀ g : Z.G, (∀ x, Z.disp g x ≤ Z.disp (g^2) x + 10*10^20) ∨
    (¬ Old f {g} ∧ ∃ v : A.nodes, g • v.val = v.val ∧
      (∀ w : A.nodes, g • w.val = w.val → w = v) ∧
      ∀ x, dist x v.val ≤ 10^35 + Z.disp (g^2) x/2 + 10^20)

include A in
theorem square_bound (alt : A.SquareAlternative) (g : Z.G) (x : Z.X) :
    Z.disp g x ≤ Z.disp (g^2) x + 4*10^35 := by
  rcases alt g with small|⟨_,v,fix,_,near⟩
  · linarith [small x]
  linarith [Stage.fixed_move x fix,near x]

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem old_local (hl : 1 ≤ L) (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (seg' : Z.Segments)
    (hyp' : Hyperbolic Z.X (10^8)) (v : A.nodes) (T : Set Z.G)
    (fix : ∀ g ∈ T, g • v.val = v.val) : Old f T ↔ LocalOld f (A.groupAt v) T := by
  let b : ℕ := 10^15
  have hb : 0 < b := by unfold b; decide
  have high : b ≤ 10^29 := by unfold b; decide
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  have pos : 0 < L := by linarith
  have scale : 4*(10:ℝ)^8 ≤ L*(2*b) := (by unfold b; norm_num : 4*(10:ℝ)^8 ≤ 2*b).trans
    (le_mul_of_one_le_left (by positivity) hl)
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap b high) (A.model_lifts model) floor
  exact P.old_at_node h seg' hyp' (by unfold b; norm_num) (A.centers pos hb (room high) le
    seg hyp scale) v T fix

include A in
theorem old_short_square (hl : 10^36 ≤ L) (ch : A.Chords) (radii : A.Radii)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (ctrl : Y.FiniteControl)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    {g : Z.G} (pow : g^r.p = 1) (old : Old f {g}) (x : Z.X)
    (move : Z.disp (g^2) x ≤ 10^15) : Z.disp g x ≤ 3000*10^15 := by
  have h : Old f (closure ({g^2} : Set Z.G)) := by
    rw [square_generates (odd r) pow]
    obtain ⟨K,hK,sub⟩ := old
    exact ⟨K,hK,zpowers_le.mpr (sub rfl)⟩
  have root : g ∈ closure ({g^2} : Set Z.G) := by
    rw [square_generates (odd r) pow]; exact mem_zpowers _
  have sm : ∀ a ∈ ({g^2} : Set Z.G), Z.disp a x ≤ 10^15 := by rintro _ rfl; exact move
  by_cases ext : A.outside (10^15) x
  · exact A.old_exterior hl ch seg hyp ctrl seg' hyp' model floor h x ext sm _ root
  unfold outside at ext
  push Not at ext
  obtain ⟨v,near⟩ := ext
  have fixes := A.inside_fixes v near (fun a ha => (sm a ha).trans (by norm_num))
  by_cases far : 10*10^15 < dist x v.val
  · obtain ⟨w,t,rfl,ft,mem,lo,hi,d⟩ := A.deep_lift v far near move
    have loc : LocalOld f (A.groupAt v) {f t} := by
      rw [ft,← A.old_local (by linarith) model floor seg hyp seg' hyp' v _
        (by rintro _ rfl; exact fixes _ (subset_closure rfl))]
      exact old_element h (subset_closure rfl)
    have sub : g ∈ (zpowers t).map f :=
      odd_root _ (odd r) pow ⟨t,mem_zpowers _,ft⟩
    obtain ⟨u,hu,eq⟩ := sub
    have b := A.finite_interior hl radii ctrl floor v mem loc lo hi d u hu
    rw [Stage.disp,← eq,← A.equiv]
    exact (Cone.quotient_short A.quotient _ _).trans (b.trans (by norm_num))
  exact (Stage.fixed_move x (fixes _ root)).trans (by linarith)

include A in
theorem old_square (hl : 10^36 ≤ L) (ch : A.Chords) (radii : A.Radii)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (ctrl : Y.FiniteControl)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    {g : Z.G} (pow : g^r.p = 1) (old : Old f {g}) (x : Z.X) :
    Z.disp g x ≤ Z.disp (g^2) x + 10*10^20 := by
  have fin := isOfFinOrder_iff_pow_eq_one.mpr ⟨r.p,r.prime.pos,pow⟩
  have sq := Stage.stable_zero (Y := Z) (show IsOfFinOrder (g^2) from fin.pow)
  obtain ⟨z,m,d⟩ := Stage.sublevel seg' hyp' (by norm_num) sq le_rfl
    (by norm_num : (0:ℝ) + 10000*10^8 ≤ 10^15) x
  have e := A.old_short_square hl ch radii seg hyp ctrl seg' hyp' model floor pow old z m
  have u := max_le (show (0:ℝ) ≤ Z.disp (g^2) x/2 from div_nonneg dist_nonneg (by norm_num))
    (by linarith : (Z.disp (g^2) x-10^15)/2 ≤ Z.disp (g^2) x/2)
  linarith [Stage.disp_base_change g x z]

theorem restore_squares (hl : 10^36 ≤ L) (ch : A.Chords) (radii : A.Radii) (axes : A.ConeAxes)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth) (ctrl : Y.FiniteControl)
    (cover' : Z.CompactCover) (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8)) (width' : Z.AxisWidth)
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor) (hist : History r.c r.p Z.G) :
    A.SquareAlternative := by
  intro g
  by_cases fin : IsOfFinOrder g
  · have pow := torsion_power hist g fin
    by_cases old : Old f {g}
    · exact Or.inl (A.old_square hl ch radii seg hyp ctrl seg' hyp' model floor pow old)
    exact Or.inr ⟨old,A.fresh_square hl ch axes seg hyp width seg' hyp' model floor pow old⟩
  exact Or.inl (Stage.infinite_square cover' seg' hyp' width' fin)

end Engel.ConeAction
