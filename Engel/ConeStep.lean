module

public import Engel.GeometricLifting

@[expose] public section

namespace Engel.ConeAction
open Subgroup NC SemidirectProduct

variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} {r : Size}
    (A : ConeAction Y Z f L (10^35))

/-- In both models the action is induced by a normalizer element
upstairs. For the pair, w takes the first factor to the second and
has the first factor's action on the finite kernel. -/
def Compatible (v : A.nodes) (r : Size) : Prop :=
  ∃ (K : Subgroup Y.G) (_ : Finite K) (α : Cp r →* MulAut K)
    (g : Y.G), g ∈ normalizer (K : Set Y.G) ∧
    (∀ x : K, (α (.ofAdd 1) x).val = g*x.val*g⁻¹) ∧
    (Nonempty (A.MatchAt v (axialMap r α)) ∨
      ∃ (m : A.MatchAt v (pairMap r α)) (w : Y.G),
        let a := m.inc (inr (Factors.inc false (.ofAdd 1)))
        let y := m.inc (inr (Factors.inc true (.ofAdd 1)))
        w*a*w⁻¹ = y ∧ ∀ x : K, w⁻¹*m.inc (inl x)*w = a⁻¹*m.inc (inl x)*a)

theorem model_of_compatible (v : A.nodes) (h : A.Compatible v r) : A.Model v r := by
  obtain ⟨K,fin,α,_,_,_,kind⟩ := h
  rcases kind with e|⟨m,_⟩
  · exact ⟨K,inferInstance,fin,α,Or.inl e⟩
  exact ⟨K,inferInstance,fin,α,Or.inr ⟨m⟩⟩

theorem switch_eq {H : Type} [Group H] (a w z : H)
    (e : w⁻¹*z*w = a⁻¹*z*a) : (a*w⁻¹)*z*(a*w⁻¹)⁻¹ = z := by
  calc
    _ = a*(w⁻¹*z*w)*a⁻¹ := by group
    _ = _ := by rw [e]; group

theorem apex_variety (hist : History r.c r.p Y.G) (v : A.nodes) (h : A.Compatible v r) :
    Engel.V r.c r.p (MulAction.stabilizer Z.G v.val) := by
  obtain ⟨K,_,α,g,hg,act,kind⟩ := h
  have ax := axial_variety r hist K g hg α act
  rcases kind with axm|⟨m,_⟩
  · obtain ⟨m⟩ := axm
    exact variety_embed m.down.symm.toMonoidHom m.down.symm.toMonoidHom
      (fun _ _ e _ => m.down.symm.injective e) ax ax
  have pair := pair_variety r α ax
  exact variety_embed m.down.symm.toMonoidHom m.down.symm.toMonoidHom
    (fun _ _ e _ => m.down.symm.injective e) pair pair

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem history_step (hl : 1 ≤ L) (compatible : ∀ v, A.Compatible v r)
    (floor : A.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8)) : Step r.c r.p f := by
  let b : ℕ := 10^15
  have hb : 0 < b := by unfold b; decide
  have high : b ≤ 10^29 := by unfold b; decide
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  have hd : (10:ℝ)^8 ≤ b := by unfold b; norm_num
  have pos : 0 < L := by linarith
  have scale : 4*(10:ℝ)^8 ≤ L*(2*b) := (by unfold b; norm_num : 4*(10:ℝ)^8 ≤ 2*b).trans
    (le_mul_of_one_le_left (by positivity) hl)
  have model := fun v => A.model_of_compatible v (compatible v)
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap b high) (A.model_lifts model) floor
  apply P.step h seg' hyp' hd A.preserved (A.centers pos hb (room high) le seg hyp scale)
    hist (fun v => A.apex_variety hist v (compatible v))
  intro v
  obtain ⟨K,_,α,_,_,_,kind⟩ := compatible v
  rcases kind with axm|⟨m,w,sw,act⟩
  · obtain ⟨m⟩ := axm
    exact Or.inl (axial_branch r α _ m.down
      (A.old_model pos hb (room high) (Bounds.cutoff_gap b high) model floor
        seg hyp scale seg' hyp' hd m))
  let a := m.inc (inr (Factors.inc false (.ofAdd 1)))
  let y := m.inc (inr (Factors.inc true (.ofAdd 1)))
  have ef (i : Bool) : f (m.inc (inr (Factors.inc i (.ofAdd 1)))) =
      (m.down (inr (gen r i))).val := by
    rw [m.commute]
    have e : pairMap r α (inr (Factors.inc i (.ofAdd 1))) = inr (gen r i) :=
      SemidirectProduct.ext rfl (fill_gen r i)
    rw [e]
  refine Or.inr (pair_branch r α _ m.down
    (A.old_model pos hb (room high) (Bounds.cutoff_gap b high) model floor
      seg hyp scale seg' hyp' hd m) (f (a*w⁻¹)) ?_ ?_)
  · intro x
    have ei : f (m.inc (inl x)) = (m.down (inl x)).val := by
      rw [m.commute]
      have eq : pairMap r α (inl x) = inl x := SemidirectProduct.ext rfl (map_one _)
      rw [eq]
    rw [← ei,← map_inv,← map_mul,← map_mul,switch_eq a w _ (act x)]
  have he : (a*w⁻¹)*y*(a*w⁻¹)⁻¹ = a := by
    change w*a*w⁻¹ = y at sw
    rw [← sw]
    group
  rw [← ef true,← ef false,← map_inv,← map_mul,← map_mul]
  exact congrArg f he

end Engel.ConeAction
