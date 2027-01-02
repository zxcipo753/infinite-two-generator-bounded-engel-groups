module

public import Engel.ConeRotation
public import Engel.PeriodicRow

@[expose] public section

namespace Engel.Cone
open Real Subgroup
variable {Y : Stage} {L ρ : ℝ}

/-- Scaled action and local kernels indexed by the actual carriers.
The subgroups have no dependence on a quotient action. -/
structure Family (Y : Stage) (L ρ : ℝ) where
  X : Type
  metric : MetricSpace X
  act : MulAction Y.G X
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1/1000
  radius : 1 ≤ ρ
  factor : 0 < L
  hyp : Hyperbolic X δ
  seg : Segments X
  φ : Y.X → X
  onto : Function.Surjective φ
  scale : ∀ x y, dist x y = L * dist (φ x) (φ y)
  equiv : ∀ (g : Y.G) x, φ (g • x) = g • φ x
  F : Set (Set X)
  strong : ∀ C ∈ F, Strong δ C
  inv : ∀ g : Y.G, ∀ C ∈ F, (g • ·) '' C ∈ F
  N : pieces δ F strong → Subgroup Y.G
  fix : ∀ W, ∀ g ∈ N W, (g • ·) '' W.val.carrier = W.val.carrier
  move : ∀ W, ∀ g ∈ N W, g ≠ 1 → ∀ x : X, π*sinh ρ ≤ dist x (g • x)
  orbits : ∃ S : Set (pieces δ F strong), S.Finite ∧
    ∀ W, ∃ g : Y.G, translate strong inv g W ∈ S
  compact : ∀ W, ∃ K : Set (Direction W), IsCompact K ∧
    ∀ x ∈ W.val.carrier, ∃ g ∈ N W, ∃ y ∈ K, g • x = y.x

attribute [instance] Family.metric Family.act

namespace Family
variable (P : Family Y L ρ)

abbrev Index := ↥(pieces P.δ P.F P.strong)

abbrev V := Point (pieces P.δ P.F P.strong) ρ

abbrev J := normalClosure (⋃ W, (P.N W : Set Y.G))

theorem local_le (W : P.Index) : P.N W ≤ P.J :=
  fun _ hg => subset_normalClosure (Set.mem_iUnion.mpr ⟨W,hg⟩)

theorem iso (g : Y.G) (x y : P.X) : dist (g • x) (g • y) = dist x y := by
  obtain ⟨u,rfl⟩ := P.onto x
  obtain ⟨v,rfl⟩ := P.onto y
  apply mul_left_cancel₀ P.factor.ne'
  rw [← P.equiv,← P.equiv,← P.scale,← P.scale,Y.iso]

noncomputable def upstairs : Stage where
  G := Y.G
  grp := Y.grp
  X := P.V
  metric := coneOff P.radius P.strong
  act := coneAction P.strong P.inv ρ
  iso := rotate_iso P.strong P.inv P.iso P.radius
  base := .base (P.φ Y.base)

theorem domains : Nonempty (Domains P.strong P.inv P.J) := by
  obtain ⟨S,fin,cov⟩ := P.orbits
  choose K ck red using P.compact
  refine ⟨⟨S,fin,cov,K,fun W _ => ck W,?_⟩⟩
  intro W _ x hx
  obtain ⟨g,hg,hy⟩ := red W x hx
  exact ⟨g,P.local_le W hg,piece_ext P.strong (P.fix W g hg),hy⟩

def tip (W : P.Index) : P.upstairs.X := Point.apex W

noncomputable def E (W : P.Index) : Subgroup Y.G :=
  MulAction.stabilizer P.upstairs.G (P.tip W)

theorem mem_E (W : P.Index) (g : Y.G) :
    g ∈ P.E W ↔ (g • ·) '' W.val.carrier = W.val.carrier :=
  fixes_apex (ρ := ρ) P.strong P.inv W g

theorem kernel_le (W : P.Index) : P.N W ≤ P.E W :=
  fun g hg => (P.mem_E W g).mpr (P.fix W g hg)

/-- The local rotation estimate holds without a hyperbolicity
assumption on the cone-off or a normal form for products. -/
theorem half_turn (W : P.Index) (g : Y.G) (hg : g ∈ P.N W) (ne : g ≠ 1)
    (x : P.upstairs.X) (near : dist (P.tip W) x ≤ ρ/4) :
    P.upstairs.disp g x = 2*dist (P.tip W) x :=
  exact_rotation P.inv P.radius W g (P.fix W g hg) (P.move W g hg ne) x near

/-- Remaining geometric inputs for the displacement proof. For a
product outside all the local subgroups one needs a periodically
developed chain with controlled turns and large total progress. -/
structure Development (P : Family Y L ρ) (D : ℝ) : Prop where
  delta : 0 ≤ D
  small : 100*D ≤ ρ
  hyperbolic : Hyperbolic P.upstairs.X D
  rows : ∀ g ∈ P.J, g ≠ 1 → (∀ W, g ∉ P.N W) →
    ∃ (k : ℕ) (q a b : ℝ), ρ/5 ≤ k*(a-2*(q+D)) ∧
      Nonempty (P.upstairs.PeriodicRow g k D q a b)

end Family
end Engel.Cone
