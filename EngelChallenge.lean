module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.ResiduallyFinite
public import Mathlib.GroupTheory.Schreier
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Group

@[expose] public section

/-! Challenge interface for the infinite two-generator bounded Engel groups of
prime exponent, their simple quotients, finite residuals, torsion-free diagonal
counterexamples, and countable embeddings into kernels of finitely presented covers. -/
namespace Engel
open Subgroup

section
variable {G : Type*} [Group G]

/-- Right-iterated commutator word `e_i(x, y)` with `e_0(x, y) = x` and
`e_{i+1}(x, y) = [e_i(x, y), y]`. -/
def e (x y : G) : ℕ → G
  | 0 => x
  | i+1 => (e x y i)⁻¹ * y⁻¹ * e x y i * y

/-- A group `G` satisfies the `n`-Engel law if `e_n(x, y) = 1` for all `x, y : G`. -/
def Law (n : ℕ) (G : Type*) [Group G] : Prop := ∀ x y : G, e x y n = 1

end

/-- Free group on two generators (`Bool`). -/
abbrev Words := FreeGroup Bool

/-- Relators of `B(k, p)`: `p`-th powers of all words and `k`-Engel commutators. -/
def rels (k p : ℕ) : Set Words :=
  Set.range (fun x : Words => x ^ p) ∪ {w | ∃ x y : Words, e x y k = w}

/-- Relatively free two-generator `k`-Engel group of exponent dividing `p`. -/
abbrev B (k p : ℕ) := PresentedGroup (rels k p)

/-- Surjection from `B(k, p)` onto `B(n, p)` for `n ≤ k` preserving the two marks. -/
theorem lowering {n k p : ℕ} (hn : n ≤ k) :
    ∃ q : B k p →* B n p, Function.Surjective q ∧
      ∀ i : Bool, q (PresentedGroup.of i) = PresentedGroup.of i := by
  sorry

/-- Exact prime exponent `p` of `B(k, p)` for `k > 0` and prime `p`. -/
theorem exponent_B {k p : ℕ} (hk : 0 < k) (hp : p.Prime) : Monoid.exponent (B k p) = p := by
  sorry

/-- Conjugacy classes of elements of exact order `p` in `G`. -/
def OrderClasses (G : Type) [Group G] (p : ℕ) : Set (ConjClasses G) :=
  ConjClasses.mk '' {x : G | orderOf x = p}

section
variable (G : Type) [Group G]

/-- Finite residual of `G`: intersection of all normal subgroups of finite index. -/
def residual : Subgroup G where
  carrier := {x | ∀ N : Subgroup G, N.Normal → N.FiniteIndex → x ∈ N}
  one_mem' := fun N _ _ => N.one_mem
  mul_mem' := fun ha hb N hn hi => N.mul_mem (ha N hn hi) (hb N hn hi)
  inv_mem' := fun ha N hn hi => N.inv_mem (ha N hn hi)

instance residual_normal : (residual G).Normal where
  conj_mem := fun _ hx g N hn hi => hn.conj_mem _ (hx N hn hi) g

end

section
open Filter

/-- Words trivial in `B(k, p)` for all sufficiently large primes `p`. -/
def tailKernel (k : ℕ) : Subgroup Words where
  carrier := {w | ∀ᶠ p : ℕ in atTop, p.Prime → PresentedGroup.mk (rels k p) w = 1}
  one_mem' := Eventually.of_forall fun _ _ => map_one _
  mul_mem' := by
    intro a b ha hb
    exact (Eventually.and ha hb).mono fun p h hp => by rw [map_mul, h.1 hp, h.2 hp, one_mul]
  inv_mem' := by
    intro a ha
    exact Eventually.mono ha fun p h hp => by rw [map_inv, h hp, inv_one]

instance tail_normal (k : ℕ) : (tailKernel k).Normal where
  conj_mem := by
    intro a ha b
    exact Eventually.mono ha fun p h hp => by rw [map_mul, map_mul, h hp, mul_one, map_inv,
      mul_inv_cancel]

end

/-- Two-generator diagonal group in the reduced product over large primes. -/
abbrev Diagonal (k : ℕ) := Words ⧸ tailKernel k

section
open Filter
variable {G H : Type*} [Group G] [Group H]

/-- A group has no nontrivial element of positive finite order. -/
def TorsionFree (G : Type*) [Group G] : Prop := ∀ x : G, ∀ r : ℕ, 0 < r → x^r = 1 → x = 1

/-- Every finitely generated subgroup is nilpotent. -/
def LocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ F : Subgroup G, Group.FG F → Group.IsNilpotent F

/-- `Diagonal k` is torsion-free. -/
theorem diagonal_torsionFree (k : ℕ) : TorsionFree (Diagonal k) := by
  sorry

/-- `Diagonal k` satisfies the `k`-Engel law. -/
theorem diagonal_law (k : ℕ) : Law k (Diagonal k) := by
  sorry

end

/-- Multiplicative presentation of `ℤ × ℤ`. -/
abbrev Zpair := Multiplicative ℤ × Multiplicative ℤ

/-- Signed exponent sums on the two free generators. -/
def sums : Words →* Zpair :=
  FreeGroup.lift (fun i => if i then (.ofAdd 1,1) else (1,.ofAdd 1))

/-- Image of `Words` in the abelianization of `Diagonal k`. -/
def marked (k : ℕ) : Words →* Abelianization (Diagonal k) :=
  Abelianization.of.comp (QuotientGroup.mk' (tailKernel k))

/-- Explicit isomorphism identifying the abelianization of `Diagonal k` with `ℤ²`. -/
theorem abelianization {k : ℕ} (hk : 0 < k) :
    ∃ e : Abelianization (Diagonal k) ≃* Zpair, ∀ w, e (marked k w) = sums w := by
  sorry

/-- Torsion-free `k`-Engel counterexample `Diagonal k` with abelianization `ℤ²`, given infinitude of `B(k, p)`. -/
theorem ordinary_example {k P : ℕ} (hk : 0 < k)
    (hi : ∀ p : ℕ, p.Prime → P < p → Infinite (B k p)) :
    closure (Set.range (QuotientGroup.mk' (tailKernel k) ∘ FreeGroup.of)) = ⊤ ∧
    TorsionFree (Diagonal k) ∧ Law k (Diagonal k) ∧ ¬ LocallyNilpotent (Diagonal k) ∧
    ∃ e : Abelianization (Diagonal k) ≃* Zpair, ∀ w, e (marked k w) = sums w := by
  sorry

/-- `k`-Engel relators on the free group over index type `I`. -/
def lawRelations (I : Type) (k : ℕ) : Set (FreeGroup I) := {w | ∃ x y, e x y k = w}

/-- Relatively free `k`-Engel group on generator set `I`. -/
abbrev RelFree (I : Type) (k : ℕ) := PresentedGroup (lawRelations I k)

/-- Every countable group embeds in a quotient of `q.ker` by a normal subgroup of `M` contained in `q.ker`. -/
def KernelCopies {M H : Type} [Group M] [Group H] (q : M →* H) : Prop :=
  ∀ (C : Type) [Group C] [Countable C], ∃ L : Subgroup M, ∃ _ : L.Normal, L ≤ q.ker ∧
    ∃ v : C →* q.ker ⧸ (L.subgroupOf q.ker), Function.Injective v

namespace Bounds

noncomputable def rounded (r : ℕ) : ℕ := ⌈Real.sinh r⌉₊

/-- Explicit bounds on the rounded scale parameter `F = ⌈sinh(10^35)⌉₊`. -/
theorem radius :
    2^(10^35 : ℕ) < rounded (10^35) ∧ rounded (10^35) < 2^(3*(5*10^34) : ℕ) := by
  sorry

def c (f : ℕ) := 10^1018 * f
def m (f : ℕ) := 3 * c f + 12
local notation "C₀" => (2^(10^20 : ℕ) : ℕ)
def A (f : ℕ) := 10^6 * (c f + 10) * C₀
def V (f : ℕ) := A f + 10^35 + 10^31 + c f + 10^1010
def L (f : ℕ) := 10^120 * 2^(2*m f) * V f ^ 2
def invEps (f : ℕ) := 10^1010 * L f
def P (f : ℕ) := 10^6 * C₀ * f * invEps f ^ 2 + c f
def R (f : ℕ) := c f * C₀
def n (f : ℕ) := 4 * R f + m f + c f + 2

noncomputable def F := rounded (10^35)

/-- Explicit Engel index bound `n f < 2^(10^36)`. -/
theorem index_lt (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : n f < 2^(10^36 : ℕ) := by
  sorry

/-- Explicit prime threshold bound `P f < 2^(n f)`. -/
theorem threshold (f : ℕ) (hf : 2^(10^35 : ℕ) < f)
    (ht : f < 2^(3*(5*10^34) : ℕ)) : P f < 2^(n f) := by
  sorry

/-- Theorem 1.1 and Corollary 1.2 for every `k ≥ n F` and prime `p > P F`. -/
theorem all_indices {p k : ℕ} (hp : p.Prime) (large : P F < p) (hk : n F ≤ k) :
    Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Group.IsPerfect S ∧ Law k S ∧ Monoid.exponent S = p := by
  sorry

/-- Theorem 1.1 and Corollary 1.2: unconditional existence of `0 < k < 2^(10^36)` with
a torsion-free perfect two-generator `k`-Engel non-locally-nilpotent group `H`, and for every
prime `p > 2^k` an infinite `B(k, p)` of exponent `p` with infinitely many order-`p` conjugacy
classes and an infinite nonabelian simple perfect `k`-Engel two-generator quotient of exponent `p`. -/
theorem main_result :
    ∃ k : ℕ, 0 < k ∧ k < 2^(10^36 : ℕ) ∧
    (∃ (H : Type) (_ : Group H) (z : Bool → H), closure (Set.range z) = ⊤ ∧
      Infinite H ∧ TorsionFree H ∧ Law k H ∧ Group.IsPerfect H ∧ ¬ LocallyNilpotent H) ∧
    ∀ p : ℕ, p.Prime → 2^k < p →
      Infinite (B k p) ∧ Monoid.exponent (B k p) = p ∧ (OrderClasses (B k p) p).Infinite ∧
      ∃ (G : Type) (_ : Group G) (q : B k p →* G), Function.Surjective q ∧
        closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite G ∧ IsSimpleGroup G ∧
        ¬ IsMulCommutative G ∧ Group.IsPerfect G ∧ Law k G ∧ Monoid.exponent G = p := by
  sorry

/-- Two-generator prime-exponent finite-residual index theorem for every prime `p > 5`. -/
theorem prime_residual_index {p : ℕ} {G : Type} [Group G] (hp : p.Prime) (size : 5 < p)
    {a : Bool → G} (gen : closure (Set.range a) = ⊤) (power : ∀ x : G, x^p = 1) :
    (residual G).FiniteIndex := by
  sorry

/-- Corollary 11.2: finite index of `residual (B k p)` and common simple quotient. -/
theorem section_result {p k : ℕ} (hp : p.Prime) (big : P F < p) (hk : n F ≤ k) :
    (residual (B k p)).FiniteIndex ∧
    ∃ (S : Type) (_ : Group S) (q : B k p →* S), Function.Surjective q ∧
      Function.Surjective (q.comp (residual (B k p)).subtype) ∧
      closure (Set.range (q ∘ PresentedGroup.of)) = ⊤ ∧ Infinite S ∧ IsSimpleGroup S ∧
      ¬ IsMulCommutative S ∧ Law k S ∧ Monoid.exponent S = p := by
  sorry

/-- The finite residual of `B(k, p)` is finitely generated and has no proper finite-index subgroup. -/
theorem residual_properties {p : ℕ} (k : ℕ) (hp : p.Prime) (big : P F < p) :
    Group.FG (residual (B k p)) ∧
    ∀ U : Subgroup (residual (B k p)), U.FiniteIndex → U = ⊤ := by
  sorry

/-- `B(k, p)` is not finitely presented for `p > P F` prime and `k ≥ n F`. -/
theorem infinite_relations {p k : ℕ} (hp : p.Prime) (big : P F < p) (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (B k p) := by
  sorry

/-- `Diagonal k` is not finitely presented for `k ≥ n F`. -/
theorem diagonal_relations {k : ℕ} (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (Diagonal k) := by
  sorry

/-- `residual (B k p)` is not finitely presented for `p > P F` prime and `k ≥ n F`. -/
theorem residual_relations {k p : ℕ} (hp : p.Prime) (big : P F < p) (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (residual (B k p)) := by
  sorry

/-- Every relatively free `k`-Engel group of rank at least two is not finitely presented for `k ≥ n F`. -/
theorem free_relations {k : ℕ} (I : Type) [Nontrivial I] (hk : n F ≤ k) :
    ¬ Group.IsFinitelyPresented (RelFree I k) := by
  sorry

section
variable {M : Type} [Group M] {k p : ℕ}
variable [Group.IsFinitelyPresented M]

/-- Countable groups embed in kernel quotients of every finitely presented cover of `B(k, p)`. -/
theorem copies_presented (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (q : M →* B k p) (onto : Function.Surjective q) : KernelCopies q := by
  sorry

/-- Countable groups embed in kernel quotients of every finitely presented cover of `RelFree I k`. -/
theorem copies_free {I : Type} [Nontrivial I] (hk : n F ≤ k)
    (q : M →* RelFree I k) (onto : Function.Surjective q) : KernelCopies q := by
  sorry

/-- Countable groups embed in kernel quotients of every finitely presented cover of `Diagonal k`. -/
theorem copies_ordinary (hk : n F ≤ k) (q : M →* Diagonal k)
    (onto : Function.Surjective q) : KernelCopies q := by
  sorry

/-- Countable groups embed in kernel quotients of every finitely presented cover of `residual (B k p)`. -/
theorem copies_residual (hp : p.Prime) (big : P F < p) (hk : n F ≤ k)
    (index : (residual (B k p)).FiniteIndex)
    (q : M →* residual (B k p)) (onto : Function.Surjective q) : KernelCopies q := by
  sorry

end

end Bounds
end Engel
