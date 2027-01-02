module

public import Engel.ConeTheorem

@[expose] public section

namespace Engel.Cone
open Metric Real Subgroup
variable {Y : Stage} {δ R : ℝ}

/-- Two pairs with the same carrier cannot be distinct. Their overlap
would bound every displacement within that carrier. -/
theorem same_carrier (C : Set Y.X) (non : C.Nonempty)
    (N M : Subgroup Y.G)
    (invariant : ∀ K ∈ ({N,M} : Set (Subgroup Y.G)), ∀ g ∈ K, ∀ x ∈ C, g • x ∈ C)
    (large : ∀ K ∈ ({N,M} : Set (Subgroup Y.G)), ∀ g ∈ K, g ≠ 1 →
      ∀ x : Y.X, 1 ≤ dist x (g • x))
    (apart : N ≠ M → ∀ x ∈ C, ∀ y ∈ C, dist x y < 1) : N = M := by
  by_contra ne
  obtain ⟨x,hx⟩ := non
  have h (K) (hk : K ∈ ({N,M} : Set (Subgroup Y.G))) : K = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    apply mem_bot.mpr
    exact by_contra fun t => (apart ne x hx _ (invariant K hk g hg x hx)).not_ge
      (large K hk g hg t x)
  exact ne ((h N (by simp)).trans (h M (by simp)).symm)

/-- The original action, with no change of metric or output space among
the hypotheses. Directions carry the intrinsic distance on each piece. -/
structure ConeInput (Y : Stage) (δ R : ℝ) where
  proper : ProperSpace Y.X
  discrete : ProperlyDiscontinuousSMul Y.G Y.X
  cover : Y.CompactCover
  seg : Y.Segments
  hyp : Hyperbolic Y.X δ
  positive : 0 < δ
  small : δ ≤ 1/10^1000
  large : 10^35 ≤ R
  C : Set (Set Y.X)
  closed : ∀ A ∈ C, IsClosed A
  strong : ∀ A ∈ C, Strong δ A
  inv : ∀ g : Y.G, ∀ A ∈ C, (g • ·) '' A ∈ C
  N : pieces δ C strong → Subgroup Y.G
  fixes : ∀ W, ∀ g ∈ N W, (g • ·) '' W.val.carrier = W.val.carrier
  equiv : ∀ W, ∀ g : Y.G, ∀ h ∈ N W, g*h*g⁻¹ ∈ N (translate strong inv g W)
  orbits : ∃ S : Set (pieces δ C strong), S.Finite ∧
    ∀ W, ∃ g : Y.G, translate strong inv g W ∈ S
  compact : ∀ W, ∃ K : Set (Direction W), IsCompact K ∧
    ∀ x ∈ W.val.carrier, ∃ g ∈ N W, ∃ y ∈ K, g • x = y.x
  move : ∀ W, ∀ g ∈ N W, g ≠ 1 → ∀ x : Y.X, 10*π*sinh R ≤ dist x (g • x)
  overlap : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → ∀ x y : Y.X,
    infDist x A ≤ 5*δ → infDist x B ≤ 5*δ →
    infDist y A ≤ 5*δ → infDist y B ≤ 5*δ → dist x y ≤ 1/10^1000

namespace ConeInput
variable (I : ConeInput Y δ R)

include I in
theorem tiny : δ ≤ 1/1000 :=
  I.small.trans (one_div_le_one_div_of_le (by norm_num)
    ((by norm_num : (1000:ℝ) ≤ 10^3).trans (pow_le_pow_right₀ (by norm_num) (by decide))))

noncomputable def family : Family Y 1 R where
  X := Y.X
  metric := Y.metric
  act := Y.act
  δ := δ
  positive := I.positive
  small := I.tiny
  radius := by linarith [I.large]
  factor := by norm_num
  hyp := I.hyp
  seg := by
    intro x y s hs hi
    obtain ⟨z,_,e,f⟩ := I.seg x y s hs hi
    exact ⟨z,show dist x z + dist z y = dist x y by linarith,e,f⟩
  φ := id
  onto := Function.surjective_id
  scale := fun _ _ => (one_mul _).symm
  equiv := fun _ _ => rfl
  F := I.C
  strong := I.strong
  inv := I.inv
  N := I.N
  fix := I.fixes
  move := by
    intro W g h n x
    have t := mul_nonneg pi_pos.le (sinh_nonneg_iff.mpr (by linarith [I.large] : 0 ≤ R))
    linarith [I.move W g h n x]
  orbits := I.orbits
  compact := I.compact

theorem quotient :
    ∃ Q : I.family.Realization, Hyperbolic Q.Z.X 15100000 ∧
      ∀ p : I.family.V, ∀ t, (∀ W, t ≤ glued p (.apex W)) →
        ∀ g ∈ I.family.J, g ≠ 1 → min (2*t) (R/5) ≤ glued p (rotate I.strong I.inv g p) := by
  have geo : Geometry Y := ⟨I.proper,I.discrete,I.cover,I.seg,
    fun x y z o => by linarith [I.hyp x y z o,I.tiny]⟩
  exact I.family.cone_theorem geo I.equiv ⟨I.small,I.closed,I.overlap⟩ I.large

end ConeInput
end Engel.Cone
