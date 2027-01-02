module

public import Engel.FreshLifts

@[expose] public section

namespace Engel
open Subgroup

theorem Stage.fixed_move {Y : Stage} (x : Y.X) {y : Y.X} {g : Y.G} (fix : g • y = y) :
    Y.disp g x ≤ 2*dist x y := by
  have e := Y.iso g x y
  rw [fix] at e
  unfold Stage.disp
  linarith [dist_triangle x y (g • x),dist_comm y (g • x)]

theorem square_generates {G : Type} [Group G] {p : ℕ} (odd : Odd p) {g : G} (pow : g^p = 1) :
    closure ({g^2} : Set G) = zpowers g := by
  rw [← zpowers_eq_closure]
  exact le_antisymm (zpowers_le.mpr ((zpowers g).pow_mem (mem_zpowers _) _))
    (zpowers_le.mpr (odd_root _ odd pow (mem_zpowers _)))

namespace ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X] {r : NC.Size}

theorem fresh_center (hl : 10^36 ≤ L) (ch : A.Chords) (axes : A.ConeAxes)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    {S : Set Z.G} (fin : Finite (closure S)) (fresh : ¬ Old f (closure S)) :
    ∃ v : A.nodes, (∀ g ∈ closure S, g • v.val = v.val) ∧
      (∀ w : A.nodes, (∀ g ∈ closure S, g • w.val = w.val) → w = v) ∧
      ∀ x d, 0 ≤ d → (∀ g ∈ S, Z.disp g x ≤ d) →
        dist x v.val ≤ 10^35 + d/2 + 10^20 := by
  let b : ℕ := 10^15
  have hb : 0 < b := by unfold b; decide
  have high : b ≤ 10^29 := by unfold b; decide
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  have hd : (10:ℝ)^8 ≤ b := by unfold b; norm_num
  have pos : 0 < L := by linarith
  have scale : 4*(10:ℝ)^8 ≤ L*(2*b) :=
    (by unfold b; norm_num : 4*(10:ℝ)^8 ≤ 2*b).trans (le_mul_of_one_le_left (by positivity) (by linarith))
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap b high) (A.model_lifts model) floor
  obtain ⟨v,fix,unique⟩ := P.fixed_node h seg' hyp' hd A.preserved (closure S) fresh
  refine ⟨v,fix,unique,fun x d nn move => ?_⟩
  have zero (g : Z.G) (hg : g ∈ S) : Z.disp g v.val ≤ 0 := by
    rw [Stage.disp,fix _ (subset_closure hg),dist_self]
  obtain ⟨y,dy,_,my⟩ := Stage.approach seg' hyp' (by norm_num) nn le_rfl move zero
  have small (g) (hg : g ∈ S) : Z.disp g y ≤ 10^15 := (my g hg).trans (by norm_num)
  have bound : dist y v.val ≤ 10^35+1400*10^15 := by
    by_cases ext : A.outside (10^15) y
    · exact A.new_exterior (by linarith) ch axes seg hyp width seg' hyp' v
        (A.model_lifts model v) fresh fix unique ext small
    unfold outside at ext
    push Not at ext
    obtain ⟨w,hw⟩ := ext
    have u := unique w (A.inside_fixes w hw (fun g hg => (small g hg).trans (by norm_num)))
    rw [u] at hw
    linarith
  linarith [dist_triangle x y v.val]

include A in
theorem restore_finite (hl : 10^36 ≤ L) (ch : A.Chords) (axes : A.ConeAxes)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth) (ctrl : Y.FiniteControl)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor) : Z.FiniteControl := by
  intro S fin x d nn move
  by_cases old : Old f (closure S)
  · obtain ⟨z,hz⟩ := Stage.finite_center seg' hyp' (closure S) fin
    obtain ⟨y,dy,_,my⟩ := Stage.approach seg' hyp' (by norm_num) nn (by norm_num : (0:ℝ) ≤ 4*10^8)
      move (fun g hg => hz g (subset_closure hg))
    intro g hg
    have m : Z.disp g y ≤ 2*10^35 := by
      by_cases ext : A.outside (10^15) y
      · exact (A.old_exterior hl ch seg hyp ctrl seg' hyp' model floor old y ext
          (fun a ha => (my a ha).trans (by norm_num)) g hg).trans (by norm_num)
      unfold outside at ext
      push Not at ext
      obtain ⟨v,hv⟩ := ext
      have fixed := A.inside_fixes v hv (fun a ha => (my a ha).trans (by norm_num)) g hg
      exact (Stage.fixed_move y fixed).trans (by linarith)
    linarith [Stage.disp_base_change g x y]
  obtain ⟨v,fix,_,bound⟩ := A.fresh_center hl ch axes seg hyp width seg' hyp' model floor fin old
  intro g hg
  exact (Stage.fixed_move x (fix g hg)).trans (by linarith [bound x d nn move])

theorem fresh_square (hl : 10^36 ≤ L) (ch : A.Chords) (axes : A.ConeAxes)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (width : Y.AxisWidth)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    {g : Z.G} (pow : g^r.p = 1) (fresh : ¬ Old f {g}) :
    ∃ v : A.nodes, g • v.val = v.val ∧ (∀ w : A.nodes, g • w.val = w.val → w = v) ∧
      ∀ x, dist x v.val ≤ 10^35 + Z.disp (g^2) x / 2 + 10^20 := by
  have e := square_generates (NC.odd r) pow
  have fin : Finite (closure ({g^2} : Set Z.G)) := by
    rw [e]
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨r.p,r.prime.pos,pow⟩).finite_zpowers
  have mem : g ∈ closure ({g^2} : Set Z.G) := by rw [e]; exact mem_zpowers g
  obtain ⟨v,fix,unique,bound⟩ := A.fresh_center hl ch axes seg hyp width seg' hyp' model floor
    fin (fun h => fresh (by obtain ⟨K,hK,sub⟩ := h; exact ⟨K,hK,Set.singleton_subset_iff.mpr (sub mem)⟩))
  refine ⟨v,fix g mem,fun w hw => unique w ?_,fun x =>
    bound x _ dist_nonneg (by rintro _ rfl; exact le_rfl)⟩
  rw [e]
  have sub : zpowers g ≤ MulAction.stabilizer Z.G w.val := zpowers_le.mpr hw
  exact fun _ hg => sub hg

end ConeAction
end Engel
