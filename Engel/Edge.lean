module

public import Engel.Variable
public import Engel.String
public import Engel.Axis

@[expose] public section

namespace Engel
open Subgroup

variable {G : Type} [Group G]

/-- Edge labels in the reflected row. The second half has the same
labels read backwards after translating by the new word. -/
def labels (a b : G) : ℕ → Set G
  | 0 => {1,b}
  | n+1 => labels a b n ∪ (fun v => W a b (n+1) * v) '' labels a b n

theorem test_labels (F : Subgroup G) (a b t : G) (n : ℕ) :
    t ∈ prefixTest F a b n ↔ ∀ v ∈ labels a b n, right t v ∈ F := by
  induction n generalizing t with
  | zero =>
    simp [prefixTest,labels,right]
  | succ n ih =>
    rw [test_succ,ih,ih,labels,Set.forall_mem_union,Set.forall_mem_image]
    simp only [right,mul_inv_rev,mul_assoc]

namespace Stage
variable {Y : Stage} {D M b₀ A W₀ : ℝ} {c p : ℕ}

def testGroup (Y : Stage) (l r : Y.X) (b₀ : ℝ) :=
  closure {u : Y.G | IsOfFinOrder u ∧ Y.Moves l r b₀ u}

theorem test_finite (initial : Y.DisplacementBound b₀ A) (e : ElementaryData Y.G)
    (l r : Y.X) (far : A < dist l r) : Finite (Y.testGroup l r b₀) := by
  have h : Group.IsVirtuallyCyclic (Y.testGroup l r b₀) := by
    by_contra hn
    exact far.not_ge (initial _ hn l r fun _ h => h.2)
  obtain ⟨K,hK,sub⟩ := e.torsion _ h
  have he : Y.testGroup l r b₀ ≤ K := by
    apply (closure_le _).mpr
    intro x hx
    exact sub _ (subset_closure hx) hx.1
  exact Finite.of_injective _ (inclusion_injective he)

theorem nearby (g : Y.G) (x y : Y.X) : Y.disp g y ≤ Y.disp g x + 2*dist x y := by
  unfold disp
  linarith [dist_triangle y x (g • y),dist_triangle x (g • x) (g • y),Y.iso g x y,dist_comm y x]

theorem disp_conjugate (g h : Y.G) (z : Y.X) : Y.disp (right g h) z = Y.disp g (h • z) := by
  unfold disp right
  rw [← Y.iso h,← mul_smul,← mul_assoc,mul_inv_cancel_left,mul_smul]

/-- A finite-order element preserving the oriented ends has small
displacement everywhere on the line, regardless of the initial bound. -/
theorem torsion_line (hyp : Hyperbolic Y.X D) (hd : 0 < D) (γ : ℝ → Y.X) (line : Cone.Line γ)
    (g : Y.G) (hg : IsOfFinOrder g) (h : ∃ B, ∀ r, Y.disp g (γ r) ≤ B) (t : ℝ) :
    Y.disp g (γ t) ≤ 100*D := by
  obtain ⟨B,hb⟩ := h
  have hp : 0 ≤ B := dist_nonneg.trans (hb 0)
  let R := 4*B + 20*D
  have hr : 0 < R := by unfold R; positivity
  have mid : Middle D B 0 (γ (t-R)) (γ (t+R)) (γ t) := by
    unfold Cone.Line at line
    simp only [Middle,gp,line,Nat.cast_zero,zero_mul,zero_add,
      show t - (t-R) = R by ring,show t - (t+R) = -R by ring,
      show t-R-(t+R) = -(2*R) by ring,show t-R-t = -R by ring,show t+R-t = R by ring,
      abs_neg,abs_of_pos hr,abs_of_pos (show 0 < 2*R by positivity)]
    unfold R
    constructor
    · linarith
    exact ⟨le_rfl,le_rfl⟩
  exact le_of_not_gt fun he => long_move hyp hd hp
    (show Y.Moves (γ (t-R)) (γ (t+R)) B g from ⟨hb _,hb _⟩) mid he hg

/-- Lines and the input width bound (11). The stabilizer preserves
the two ends individually, so every translate has bounded synchronous
distance, with no uniform bound required in this hypothesis. -/
def Width (Y : Stage) (e : ElementaryData Y.G) (W₀ : ℝ) : Prop :=
  ∀ g, ¬ IsOfFinOrder g → ∃ γ : ℝ → Y.X, Cone.Line γ ∧
    (∀ h ∈ e.E g, ∃ B, ∀ r, Y.disp h (γ r) ≤ B) ∧
    ∀ x, ∃ t, dist x (γ t) ≤ Y.disp g x/2 + W₀

/-- A junction and its reflected copy near the long chord rule out
an infinite-order simultaneous mover of the two ends. -/
theorem edge_torsion (hyp : Hyperbolic Y.X D) (hd : 0 < D) (hm : 2*D ≤ M)
    (e : ElementaryData Y.G) (width : Y.Width e W₀)
    (bound : Y.DisplacementBound (3*M) A)
    (w : Y.G) (hw : IsOfFinOrder w) (x q : Y.X)
    (far : A < dist x q) (long : M + 2*W₀ + 100*D < dist x (w • x))
    (junction : ∀ z ∈ ({q,w • q} : Set Y.X), ∃ t, dist x t + dist t (w • x) = dist x (w • x) ∧
      dist t z ≤ M/2)
    (g : Y.G) (move : Y.Moves x (w • x) M g) : IsOfFinOrder g := by
  by_contra inf
  have small (z : Y.X) (hz : z ∈ ({q,w • q} : Set Y.X)) : Y.disp g z ≤ 3*M := by
    obtain ⟨t,ht,he⟩ := junction z hz
    linarith [segment_move hyp g x _ t ht move.1 move.2,nearby g t z]
  have vc : Y.elementary g (right g w) := by
    by_contra hn
    apply far.not_ge
    apply bound _ hn
    rintro _ (rfl|h)
    · exact ⟨by linarith [move.1],small _ (Set.mem_insert _ _)⟩
    obtain rfl : _ = right g w := h
    rw [Moves,disp_conjugate,disp_conjugate]
    exact ⟨by linarith [move.2],small _ (Set.mem_insert_of_mem _ rfl)⟩
  have mem := e.maximal g inf _ vc (subset_closure (Set.mem_insert _ _))
  have he := e.rigidity g inf w (mem (subset_closure (Set.mem_insert_of_mem _ rfl)))
  obtain ⟨γ,line,par,wd⟩ := width g inf
  obtain ⟨t,ht⟩ := wd x
  have upper := nearby w (γ t) x
  rw [dist_comm (γ t) x] at upper
  change _ < Y.disp w x at long
  linarith [torsion_line hyp hd γ line w hw (par _ he) t,move.1]
/-- The endpoint test on the reference edge. The middle hypotheses
are precisely the use of the row estimates at the two trisection
points of each edge. The original F and its prefix subgroup are retained. -/
theorem endpoint (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (hist : History c p Y.G) (e : ElementaryData Y.G) (width : Y.Width e W₀)
    (initial : Y.DisplacementBound b₀ A) (hb : 140*D ≤ b₀) (ha : 0 ≤ A)
    (hm : 2*D ≤ M) (a b : Y.G) (n : ℕ)
    (hw : IsOfFinOrder (W a b n)) (x q l r : Y.X)
    (far : A + 100*((c:ℝ)+12)*(3*M+b₀) < dist x q)
    (long : M + 2*W₀ + 100*D < dist x (W a b n • x))
    (junction : ∀ z ∈ ({q,W a b n • q} : Set Y.X), ∃ t,
      dist x t + dist t (W a b n • x) = dist x (W a b n • x) ∧ dist t z ≤ M/2)
    (tests : ∀ u ∈ labels a b n, ∀ z ∈ ({l,r} : Set Y.X),
      ∃ t, Middle D M 0 x (W a b n • x) t ∧ dist t (u • z) ≤ 20*D)
    (g : Y.G) (move : Y.Moves x (W a b n • x) M g) :
    g ∈ prefixTest (Y.testGroup l r b₀) a b n := by
  have bd := variable_displacement seg hyp hd hist e (by linarith) ha initial
    (show 0 ≤ 3*M by linarith)
  have tors := edge_torsion hyp hd hm e width bd _ hw _ _ far long junction _ move
  apply (test_labels _ _ _ _ _).mpr
  intro u hu
  apply Subgroup.subset_closure
  have small (z : Y.X) (hz : z ∈ ({l,r} : Set Y.X)) : Y.disp (right g u) z ≤ b₀ := by
    obtain ⟨t,ht,he⟩ := tests u hu z hz
    have h : Y.disp g t ≤ 100*D := le_of_not_gt (fun h' =>
      long_move hyp hd (by linarith) move ht h' tors)
    rw [disp_conjugate]
    linarith [nearby g t (u • z)]
  exact ⟨torsion_conj tors (isConj_iff.mpr ⟨u⁻¹,by rw [inv_inv]; rfl⟩),
    small _ (Set.mem_insert _ _),small _ (Set.mem_insert_of_mem _ rfl)⟩

/-- Transfer of the test to every translate by the two long-edge
generators, using the normalization proved in Proposition 4.4. -/
theorem translated_endpoint (hist : History c p Y.G) (hc : 2 ≤ c)
    (F : Subgroup Y.G) [Finite F] (a b : Y.G) (n : ℕ) (hn : 3*c ≤ n)
    (x : Y.X) (endtest : ∀ g, Y.Moves x (W a b n • x) M g → g ∈ prefixTest F a b n)
    (h : Y.G) (hh : h ∈ closure ({a,W a b (n+1)} : Set Y.G)) (g : Y.G)
    (move : Y.Moves (h • x) (h • W a b n • x) M g) :
    g ∈ prefixTest F a b n := by
  obtain ⟨_,ha,hw⟩ := saturation hist hc F a b n hn
  have sub : closure ({a,W a b (n+1)} : Set Y.G) ≤ normalizer (prefixTest F a b n : Set Y.G) := by
    rw [closure_le]
    rintro _ (rfl|rfl)
    · exact ha
    · exact (hw _ (by omega : c ≤ n+1)).1
  have h₁ := endtest (right g h) (by rwa [Moves,disp_conjugate,disp_conjugate])
  have h₂ := (mem_normalizer_iff.mp (sub hh) _).mp h₁
  rwa [show h * right g h * h⁻¹ = g by unfold right; group] at h₂

end Stage
end Engel
