module

public import Engel.Restore
public import Engel.VertexDescent

@[expose] public section

namespace Engel.ConeAction
open Bounds Subgroup

variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ}

/-- Trivial apex stabilizers do not fit the later axial and pair
models. At an exterior finite orbit centre lift all powers through
the order, and apply the kernel inequality to the last power. -/
theorem initial_torsion (A : ConeAction Y Z f L ρ)
    (start : ∀ g : Y.G, IsOfFinOrder g → g = 1)
    (tips : ∀ v : A.nodes, ∀ g : Z.G, g • v.val = v.val → g = 1)
    {D b : ℝ} (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (hb : 0 < b)
    (big : 1000*b ≤ ρ) (hd : D ≤ b) (g : Z.G) (ord : IsOfFinOrder g) : g = 1 := by
  obtain ⟨z,hz⟩ := Stage.finite_center seg hyp (zpowers g) ord.finite_zpowers
  by_cases h : A.outside b z
  · obtain ⟨v,rfl⟩ := A.quotient.onto z
    obtain ⟨n,hn,eq⟩ := isOfFinOrder_iff_pow_eq_one.mp ord
    obtain ⟨u,rfl,hu⟩ := A.lift_powers hb big h g n hn
      (fun i _ => (hz _ (npow_mem_zpowers g i)).trans (by linarith))
    have e : u^n = 1 := by
      by_contra ne
      have a := A.outside_gap hb.le big h (u^n) (by rw [map_pow,eq]) ne
      rw [hu n le_rfl,eq,Stage.disp,one_smul,dist_self] at a
      linarith
    rw [start _ (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,e⟩),map_one]
  unfold outside at h
  push Not at h
  obtain ⟨v,hv⟩ := h
  apply tips v
  by_contra ne
  have far := A.separated (⟨_,A.preserved g _ v.property⟩ : A.nodes) v
    (fun e => ne (congrArg Subtype.val e))
  change 2*ρ ≤ dist (g • v.val) v.val at far
  have m := hz g (mem_zpowers g)
  unfold Stage.disp at m
  linarith [dist_triangle (g • v.val) (g • z) v.val,dist_triangle (g • z) z v.val,
    Z.iso g v.val z,dist_comm z (g • z),dist_comm z v.val]

theorem survives (A : ConeAction Y Z f L ρ) (hl : 1 ≤ L) (x : Y.X)
    (g : Y.G) (ne : g ≠ 1) (short : Y.disp g x < ρ/5) : f g ≠ 1 := by
  intro e
  have h : 0 ≤ Y.disp g x := dist_nonneg
  have k := A.kernel (A.base x) ρ (by linarith) (A.rim x) g e ne
  rw [← A.action,min_eq_right (by linarith)] at k
  exact short.not_ge (k.trans ((le_mul_of_one_le_left dist_nonneg hl).trans (A.short _ _)))

theorem contracted (A : ConeAction Y Z f L ρ) (hl : 2 ≤ L)
    (base : A.project (A.base Y.base) = Z.base) (g : Y.G) :
    Z.disp (f g) Z.base ≤ Y.disp g Y.base / 2 := by
  unfold Stage.disp
  rw [← base,← A.equiv,← A.action]
  apply (Cone.quotient_short A.quotient _ _).trans
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  exact (mul_le_mul_of_nonneg_right hl dist_nonneg).trans (A.short _ _)

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem initial_lift (u : ℕ) (A : ConeAction Y Z f (invEps u) (10^35))
    (start : ∀ g : Y.G, IsOfFinOrder g → g = 1)
    (seg : Z.Segments) (hyp : Hyperbolic Z.X (10^8))
    (a h : Z.G) (k : ℕ)
    (short : ∀ i ≤ k, ¬ Z.elementary a (W a h i) ∧ Z.energy a (W a h i) ≤ 10^27) :
    ∃ x y, f x = a ∧ f y = h ∧ (IsOfFinOrder x → IsConj a h → IsConj x y) ∧
      ∀ i ≤ k, f (W x y i) = W a h i ∧ Y.energy x (W x y i) ≤ (U u:ℝ) := by
  have hb : 0 < (10:ℕ)^29 := by decide
  have le : 8*(10:ℝ)^27 ≤ 10*((10^29:ℕ):ℝ) := by norm_num
  have hl : 0 < (invEps u:ℝ) := (by norm_num : (0:ℝ) < 10^20).trans_le (width _)
  let C := A.exterior hl hb (room le_rfl) le
  have mark : C.SingletonMark := by
    intro v hv g u fin eq d
    have e := start g fin
    rw [e,map_one] at eq
    have a : u = 1 := by
      by_contra ne
      have t := C.separation v hv u eq.symm ne
      linarith
    rw [a,e]
  have cap : (U u:ℝ) = (invEps u:ℝ)*cutoff (10^29) :=
    cutoff_eq (invEps u) (10^34) (10^29) (by decide)
  rw [cap]
  exact C.string_lift (by norm_num) seg hyp (by norm_num) mark a h k short

end Engel.ConeAction
