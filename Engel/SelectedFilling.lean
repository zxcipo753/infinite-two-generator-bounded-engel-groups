module

public import Engel.MaximalSelection
public import Engel.PieceStabilizer
public import Engel.MetricQuotient

@[expose] public section

namespace Engel.ConeAction
open Cone Stage Subgroup NC
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)
    {X : Type} [MetricSpace X] [MulAction Y.G X] {δ : ℝ} {F : Set (Set X)}
    (h : ∀ C ∈ F, Strong δ C) (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (ι : Point (pieces δ F h) ρ ≃ A.V)
    (action : ∀ g u, ι (rotate h inv g u) = g • ι u)
    (tips : A.apex = Set.range (fun W => ι (.apex W)))

include action tips in
theorem fixed_piece {C : Set X} (hc : C ∈ F) :
    ∃ v : A.nodes, ∀ g : Y.G, (g • ·) '' C = C → f g • v.val = v.val := by
  let W : pieces δ F h := ⟨strongPiece C (h _ hc),⟨C,hc⟩,rfl⟩
  have hv : ι (.apex W) ∈ A.apex := by rw [tips]; exact ⟨W,rfl⟩
  refine ⟨⟨_,_,hv,rfl⟩,fun g hg => ?_⟩
  change f g • A.project (ι (.apex W)) = _
  rw [← A.equiv,← action,(fixes_apex h inv W g).mpr hg]

include action tips in
theorem short_axial [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X] {T : ℝ}
    (axial : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ T →
      ∃ C ∈ F, (a • ·) '' C = C)
    (a : Y.G) (inf : ¬ IsOfFinOrder a) (t) (st : Y.Stable a t) (le : t ≤ T) :
    IsOfFinOrder (f a) := by
  obtain ⟨C,hc,e⟩ := axial a inf t st le
  obtain ⟨v,hv⟩ := A.fixed_piece h inv ι action tips hc
  let Q := MulAction.stabilizer Z.G v.val
  have fin : Finite Q := ((finite_movers v.val 0).subset
    (show (Q : Set Z.G) ⊆ _ from fun g hg => by
      change dist v.val (g • v.val) ≤ 0
      rw [show g • v.val = v.val from hg,dist_self])).to_subtype
  exact NC.finite_order Q _ (hv a e)

include action tips in
theorem selected_pair {D B : ℝ} {P : Set (Subgroup Y.G)} {hull : Subgroup Y.G → Set Y.X}
    (c : Y.Candidates D B P hull) (φ : Y.X → X)
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (retain : ∀ E ∈ MaxPairs P, φ '' hull E ∈ F)
    (invariant : ∀ E ∈ P, ∀ g ∈ E, (g • ·) '' hull E = hull E)
    {m : ℕ} {a b : Y.G} (candidate : ∃ E ∈ P, Y.pairSpan m a b ≤ E) :
    ∃ v : A.nodes, f a • v.val = v.val ∧ f (W a b m) • v.val = v.val := by
  obtain ⟨E,he,le⟩ := candidate
  obtain ⟨U,hu,eu⟩ := c.maximal_above he
  obtain ⟨v,fix⟩ := A.fixed_piece h inv ι action tips (retain U hu)
  have mem (g) (hg : g ∈ Y.pairSpan m a b) : f g • v.val = v.val := by
    apply fix
    calc
      _ = φ '' ((g • ·) '' hull U) := by
        simp only [Set.image_image,equiv]
      _ = _ := by rw [invariant U hu.1 g (eu (le hg))]
  exact ⟨v,mem _ (subset_closure (Set.mem_insert _ _)),
    mem _ (subset_closure (Set.mem_insert_of_mem _ rfl))⟩

end Engel.ConeAction

namespace Engel.Cone
open Stage Subgroup NC
variable {Y : Stage} [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    {X : Type} [MetricSpace X] [MulAction Y.G X] {L D B δ : ℝ}
    {P : Set (Subgroup Y.G)} {hull : Subgroup Y.G → Set Y.X} {F : Set (Set X)}

/-- Form the simultaneous quotient. The input names the pieces before
quotienting. The marked fixed points and torsion images are conclusions.
The last implication isolates the extra local data used for (22). -/
theorem selected_filling (d : Scales) (hl : 0 < L) (cover : Y.CompactCover)
    (hd : 0 < δ) (small : δ ≤ 1/1000) (hyp : Hyperbolic X δ) (seg : Segments X)
    (h : ∀ C ∈ F, Strong δ C) (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (φ : Y.X → X) (onto : Function.Surjective φ)
    (scale : ∀ x y, dist x y = L*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (c : Y.Candidates D B P hull)
    (retain : ∀ E ∈ MaxPairs P, φ '' hull E ∈ F)
    (invariant : ∀ E ∈ P, ∀ g ∈ E, (g • ·) '' hull E = hull E)
    (source : ∀ a b, IsOfFinOrder a → IsOfFinOrder b → d.ell ≤ Y.energy a b →
      Y.energy a b ≤ 3*d.ell → ∃ E ∈ P, Y.pairSpan d.m a b ≤ E)
    (axial : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 →
      ∃ C ∈ F, (a • ·) '' C = C)
    (N : F → Subgroup Y.G)
    (J : Subgroup Y.G) [J.Normal] (normal : J = normalClosure (⋃ C, (N C : Set Y.G)))
    (domains : Domains h inv J)
    (kernel : ∀ p : Point (pieces δ F h) (10^35), ∀ t ≥ (0:ℝ),
      (∀ W, t ≤ glued p (.apex W)) → ∀ g ∈ J, g ≠ 1 →
      min (2*t) (10^35/5) ≤ glued p (rotate h inv g p)) :
    ∃ (Z : Stage) (f : Y.G →* Z.G) (A : ConeAction Y Z f L (10^35))
      (ι : Point (pieces δ F h) (10^35) ≃ A.V),
      f.ker = normalClosure (⋃ C, (N C : Set Y.G)) ∧
      (∀ u v, dist (ι u) (ι v) = glued u v) ∧ (∀ g u, ι (rotate h inv g u) = g • ι u) ∧
      (∀ x, A.base x = ι (.base (φ x))) ∧ A.apex = Set.range (fun W => ι (.apex W)) ∧
      IsCoveringMapOn A.project A.nodesᶜ ∧ A.project (A.base Y.base) = Z.base ∧
      ProperSpace Z.X ∧ ProperlyDiscontinuousSMul Z.G Z.X ∧ Z.CompactCover ∧
      Z.Segments ∧ A.Chords ∧ A.Radii ∧
      (∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 → IsOfFinOrder (f a)) ∧
      ∀ a b, IsOfFinOrder a → IsOfFinOrder b → d.ell ≤ Y.energy a b → Y.energy a b ≤ 3*d.ell →
        ∃ v : A.nodes, f a • v.val = v.val ∧ f (W a b d.m) • v.val = v.val ∧
          ∀ r : Size, History r.c r.p Y.G → A.StabilizerInput v r →
            f (W a b (d.m+r.c)) = f a := by
  obtain ⟨Z,f,A,ι,ker,metric,action,base,tips,cov,bp,pr,di,co,se,ch,rad⟩ :=
    metric_quotient (by norm_num) hl cover hd small hyp seg h inv φ onto scale equiv J domains kernel
  refine ⟨Z,f,A,ι,ker.trans normal,metric,action,base,tips,cov,bp,pr,di,co,se,ch,rad,
    A.short_axial h inv ι action tips axial,?_⟩
  intro a b ha hb lo hi
  obtain ⟨v,l,k⟩ := A.selected_pair h inv ι action tips c φ equiv retain invariant
    (source a b ha hb lo hi)
  refine ⟨v,l,k,fun r hist model => ?_⟩
  exact pair_filling a b f (MulAction.stabilizer Z.G v.val) l k
    (A.apex_variety hist v (A.from_stabilizer model)).2.1

end Engel.Cone
