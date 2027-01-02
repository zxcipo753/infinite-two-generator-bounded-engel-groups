module

public import Engel.ConeChart
public import Engel.Births

@[expose] public section

namespace Engel.ConeAction
open Subgroup NC SemidirectProduct
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ} (A : ConeAction Y Z f L ρ)

/-- Identification of both stabilizers with a local model, including
the commuting square for the quotient. -/
structure MatchAt (v : A.nodes) {E Q : Type} [Group E] [Group Q] (π : E →* Q) where
  inc : E →* Y.G
  inj : Function.Injective inc
  range_eq : inc.range = A.groupAt v
  down : Q ≃* MulAction.stabilizer Z.G v.val
  commute : ∀ x, f (inc x) = (down (π x)).val

namespace MatchAt
variable {A} {v : A.nodes} {E Q : Type} [Group E] [Group Q] {π : E →* Q}
    (m : A.MatchAt v π)

def j := (MulAction.stabilizer Z.G v.val).subtype.comp m.down.toMonoidHom

theorem injective : Function.Injective m.j :=
  fun _ _ e => m.down.injective (Subtype.ext e)

def embedding : ApexEmbedding f π where
  inc := m.inc
  inj := m.inj
  kernel x y := by
    rw [m.commute,m.commute]
    exact m.injective.eq_iff

theorem old_iff (T : Set Q) :
    LocalOld f (A.groupAt v) (m.j '' T) ↔ Old π T := by
  rw [← m.range_eq]
  exact m.embedding.local_iff m.j m.injective m.commute T

include m in
theorem lifts (turn : TurnTest E) (mark : LocalTransport π) :
    LocalLifts f (A.groupAt v) := by
  rw [← m.range_eq]
  exact m.embedding.lifts turn mark

end MatchAt

def Model (v : A.nodes) (r : Size) : Prop :=
  ∃ (K : Type) (_ : Group K) (_ : Finite K) (α : Cp r →* MulAut K),
    Nonempty (A.MatchAt v (axialMap r α)) ∨ Nonempty (A.MatchAt v (pairMap r α))

theorem model_lifts {r : Size} (model : ∀ v, A.Model v r) (v : A.nodes) :
    LocalLifts f (A.groupAt v) := by
  obtain ⟨K,_,_,α,t|t⟩ := model v <;> obtain ⟨m⟩ := t
  · exact m.lifts (axial_turns r α) (axial_local r α)
  exact m.lifts (pair_turns r α) (pair_local r α)

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem transition {r : Size} (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    (small : 2*Bounds.cutoff b < 10*Real.pi*Real.sinh ρ)
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor) (v : A.nodes)
    {D D' : ℝ} (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (scale : 4*D ≤ L*(2*b))
    (hyp' : Hyperbolic Z.X D') (hd : D' ≤ b) :
    ChartTransition Y Z f r.p := by
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  let P := A.charts hl hb big le h small (A.model_lifts model) floor
  refine Or.inr ⟨_,_,_,_,P,v,h,hyp',hd,A.centers hl hb big le seg hyp scale,?_⟩
  obtain ⟨K,g,fin,α,t|t⟩ := model v <;> obtain ⟨m⟩ := t
  · exact ⟨r,rfl,K,g,fin,α,Or.inl ⟨m.embedding,m.j,m.injective,m.range_eq,m.commute,
      fun x => (m.down x).property⟩⟩
  exact ⟨r,rfl,K,g,fin,α,Or.inr ⟨m.embedding,m.j,m.injective,m.range_eq,m.commute,
    fun x => (m.down x).property⟩⟩

theorem old_model {r : Size} (hl : 0 < L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    (small : 2*Bounds.cutoff b < 10*Real.pi*Real.sinh ρ)
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    {D D' : ℝ} (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (scale : 4*D ≤ L*(2*b))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X D') (hd : D' ≤ b)
    {v : A.nodes} {E Q : Type} [Group E] [Group Q] {π : E →* Q}
    (m : A.MatchAt v π) (T : Set Q) : Old f (m.j '' T) ↔ Old π T := by
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  let P := A.charts hl hb big le h small (A.model_lifts model) floor
  apply Iff.trans _ (m.old_iff T)
  apply P.old_at_node h seg' hyp' (by linarith) (A.centers hl hb big le seg hyp scale) v
  rintro _ ⟨x,_,rfl⟩
  exact (m.down x).property

end Engel.ConeAction
