module

public import Engel.SquarePassage
public import Engel.StabilizerImage
public import Engel.Upstairs

@[expose] public section

namespace Engel.ConeAction
open Cone NC Subgroup SemidirectProduct
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))

/-- The upstairs stabilizer, its intersection with the filling kernel
and the conjugator of the two factors in the pair case. -/
def StabilizerInput (v : A.nodes) (r : Size) : Prop :=
  ∃ (K : Subgroup Y.G) (_ : Finite K) (α : Cp r →* MulAut K)
    (g : Y.G), g ∈ normalizer (K : Set Y.G) ∧
    (∀ x : K, (α (.ofAdd 1) x).val = g*x.val*g⁻¹) ∧
    ((∃ i : AxialE r α →* Y.G, Function.Injective i ∧ i.range = A.groupAt v ∧
      f.ker.comap i = (axialMap r α).ker) ∨
     ∃ (i : PairE r α →* Y.G) (w : Y.G), Function.Injective i ∧ i.range = A.groupAt v ∧
      f.ker.comap i = (pairMap r α).ker ∧
      (let a := i (inr (Factors.inc false (.ofAdd 1)))
       let y := i (inr (Factors.inc true (.ofAdd 1)))
       w*a*w⁻¹ = y ∧ ∀ x : K, w⁻¹*i (inl x)*w = a⁻¹*i (inl x)*a))

theorem from_stabilizer {v : A.nodes} {r : Size} (input : A.StabilizerInput v r) :
    A.Compatible v r := by
  obtain ⟨K,fin,α,g,hg,h,q⟩ := input
  refine ⟨K,fin,α,g,hg,h,?_⟩
  rcases q with ⟨i,inj,ran,ker⟩|⟨i,w,inj,ran,ker,act⟩
  · obtain ⟨m,_⟩ := A.match_of_kernel v _ (axial_onto r α) i inj ran ker
    exact Or.inl ⟨m⟩
  obtain ⟨m,eq⟩ := A.match_of_kernel v _ (pair_onto r α) i inj ran ker
  exact Or.inr ⟨m,w,by rw [eq]; exact act⟩

/-- The rim condition follows from containment of the selected axes
in the corresponding pieces. -/
theorem axes_on_rims {X : Type} [MetricSpace X] {D : ℝ}
    {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (φ : Y.X → X) (ι : Point (pieces D F h) (10^35) ≃ A.V)
    (metric : ∀ u v, dist (ι u) (ι v) = glued u v)
    (base : ∀ x, A.base x = ι (.base (φ x)))
    (apex : A.apex = Set.range (fun W => ι (.apex W)))
    (axes : ∀ W : pieces D F h, ∀ g : Y.G, g • ι (.apex W) = ι (.apex W) →
      ¬ IsOfFinOrder g → ∃ γ, Y.AxisLine g γ ∧ ∀ t, φ (γ t) ∈ W.val.carrier) :
    A.ConeAxes := by
  intro v g hg inf
  have mem := (A.vertex_spec v).1
  rw [apex] at mem
  obtain ⟨W,e⟩ := mem
  change ι (.apex W) = A.vertex v at e
  obtain ⟨γ,a,p⟩ := axes W g (by rw [e]; exact hg) inf
  refine ⟨γ,a,fun t => ?_⟩
  rw [dist_comm,← e,base,metric]
  exact Coord.from_apex (by norm_num) (pieces_laws h) (pieces_nonempty h) (.rim (p t))

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]
    [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]

/-- Passage at the manuscript scale, conditional on the metric and
kernel conclusions of the cone theorem. Both actions are geometric.
No width, generator or square estimate is assumed for the output. -/
theorem passage {u : ℕ} (B : ConeAction Y Z f (Bounds.invEps u) (10^35))
    {r : Size} (cls : r.c = Bounds.c u)
    (hist : History r.c r.p Y.G)
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (initial : Y.DisplacementBound (10^15) (Bounds.A u)) (width : Y.AxisWidth)
    (ctrl : Y.FiniteControl) (cover' : Z.CompactCover)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    {X : Type} [MetricSpace X] [MulAction Y.G X] {D : ℝ}
    (hd : 0 < D) (small : D ≤ 1/1000) (baseHyp : Hyperbolic X D) (baseSeg : Cone.Segments X)
    {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C) (two : Nontrivial F)
    (inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (φ : Y.X → X) (onto : Function.Surjective φ)
    (scale : ∀ x y, dist x y = (Bounds.invEps u:ℝ)*dist (φ x) (φ y))
    (equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x)
    (ι : Point (pieces D F h) (10^35) ≃ B.V)
    (metric : ∀ a b, dist (ι a) (ι b) = glued a b)
    (action : ∀ g x, ι (rotate h inv g x) = g • ι x)
    (base : ∀ x, B.base x = ι (.base (φ x)))
    (apex : B.apex = Set.range (fun W => ι (.apex W)))
    (axes : ∀ W : pieces D F h, ∀ g : Y.G, g • ι (.apex W) = ι (.apex W) →
      ¬ IsOfFinOrder g → ∃ γ, Y.AxisLine g γ ∧ ∀ t, φ (γ t) ∈ W.val.carrier)
    (up : ∀ v, B.StabilizerInput v r) (floor : B.LengthFloor)
    (kill : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 → IsOfFinOrder (f a)) :
    ¬ Group.IsVirtuallyCyclic Z.G ∧ Step r.c r.p f ∧ History r.c r.p Z.G ∧
    (∀ v, B.Compatible v r) ∧
    (∀ (v : B.nodes) (T : Set Z.G), (∀ g ∈ T, g • v.val = v.val) → (Old f T ↔ LocalOld f (B.groupAt v) T)) ∧
    (∀ S : Subgroup Z.G, Finite S → ¬ Old f S → ∃! v : B.nodes, ∀ g ∈ S, g • v.val = v.val) ∧
    (∀ g : Z.G, ¬ IsOfFinOrder g → ∃ t, Z.Stable g t ∧
      1/((Bounds.invEps u:ℝ)*Bounds.cutoff (10^15)) ≤ t) ∧
    Z.DisplacementBound (10^15) (Bounds.A u) ∧ Z.AxisWidth ∧ Z.FiniteControl ∧
    B.SquareAlternative ∧ ∀ g x, Z.disp g x ≤ Z.disp (g^2) x + 4*10^35 := by
  have big := Bounds.finite_scale u
  have hl : 1 ≤ (Bounds.invEps u:ℝ) := by linarith
  have compat := fun v => B.from_stabilizer (up v)
  have model := fun v => B.model_of_compatible v (compat v)
  have step := B.history_step hl compat floor hist seg hyp seg' hyp'
  have next := History.next f hist step
  have ch := B.glued_chords (by norm_num) (by linarith) hd small baseHyp baseSeg h φ scale
    (fun x y => by rw [base,base,metric]; rfl)
  have radii := B.glued_radii (by norm_num) (by linarith) (by linarith) h inv φ onto scale equiv
    ι metric action apex
  have ax := B.axes_on_rims h φ ι metric base apex axes
  have wd := B.restore_width (Bounds.width u) ch cover seg hyp width seg' hyp'
  have sq := B.restore_squares big ch radii ax seg hyp width ctrl cover' seg' hyp' wd model floor next
  refine ⟨B.non_elementary_upstairs hl compat floor hist seg hyp seg' hyp' baseSeg h two ι metric apex,
    step,next,compat,B.old_local hl model floor seg hyp seg' hyp',?_,B.restore_length seg' hyp' kill,
    B.restore_displacement cover seg hyp (cls ▸ hist) (odd r) initial seg' hyp',wd,
    B.restore_finite big ch ax seg hyp width ctrl seg' hyp' model floor,sq,B.square_bound sq⟩
  intro S fin fresh
  have e : closure (S : Set Z.G) = S := Subgroup.closure_eq S
  obtain ⟨v,fix,unique,_⟩ := B.fresh_center big ch ax seg hyp width seg' hyp' model floor
    (S := (S : Set Z.G)) (by rwa [e]) (by rwa [e])
  rw [e] at fix unique
  exact ⟨v,fix,unique⟩

end Engel.ConeAction
