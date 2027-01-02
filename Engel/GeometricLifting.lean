module

public import Engel.LocalModels

@[expose] public section

/-! The two marking scales and the smaller string scale for the
manuscript radius. The supplied action is on the actual metric orbit
quotient and the two kinds of local models are the semidirect products. -/
namespace Engel.ConeAction
open Subgroup NC
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} {r : Size}
    (A : ConeAction Y Z f L (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem room {b : ℕ} (high : b ≤ 10^29) : 1000*(b:ℝ) ≤ 10^35 := by
  have : (b:ℝ) ≤ 10^29 := by exact_mod_cast high
  linarith

theorem lift_marks (hl : 1 ≤ L) {b : ℕ} (low : 10^15 ≤ b) (high : b ≤ 10^29)
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (F H : Subgroup Y.G) (fin : Finite F) (hin : Finite H) (q : Z.G) :
    ∃ t : Y.G, ∀ x ∈ F, ∀ y ∈ H, q*f x*q⁻¹ = f y → t*x*t⁻¹ = y := by
  have hb : 0 < b := by omega
  have lo : (10:ℝ)^15 ≤ b := by exact_mod_cast low
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  have pos : 0 < L := by linarith
  let C := A.exterior pos hb (room high) le
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap b high) (A.model_lifts model) floor
  have cen : C.Centers := A.centers pos hb (room high) le seg hyp
    ((by linarith : 4*(10:ℝ)^8 ≤ 2*b).trans (le_mul_of_one_le_left (by positivity) hl))
  exact C.marked cen (P.small_mark h seg' hyp' (by linarith) cen) F H fin hin q

theorem lift_generators (hl : 1 ≤ L) {b : ℕ} (low : 10^15 ≤ b) (high : b ≤ 10^29)
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (T : Set Y.G) (fin : Finite (closure T)) (u : A.V) (ext : A.outside b (A.project u))
    (move : ∀ a ∈ T, Z.disp (f a) (A.project u) ≤ 5*b) :
    ∃ l : T → Y.G, (∀ a, f (l a) = f a.val ∧
      dist u (l a • u) = Z.disp (f a.val) (A.project u)) ∧
      Finite (closure (Set.range l)) ∧ ∃ t : Y.G, ∀ a : T, t*a.val*t⁻¹ = l a := by
  have hb : 0 < b := by omega
  have lo : (10:ℝ)^15 ≤ b := by exact_mod_cast low
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  have pos : 0 < L := by linarith
  let C := A.exterior pos hb (room high) le
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap b high) (A.model_lifts model) floor
  have cen : C.Centers := A.centers pos hb (room high) le seg hyp
    ((by linarith : 4*(10:ℝ)^8 ≤ 2*b).trans (le_mul_of_one_le_left (by positivity) hl))
  choose l e d using fun a : T => C.small u ext (f a.val)
    ((move a.val a.property).trans (by linarith))
  exact ⟨l,fun a => ⟨e a,d a⟩,
    P.generators h seg' hyp' (by linarith) cen fin u ext move l e
      (fun a => (d a).trans_le ((move _ a.property).trans (by linarith)))⟩

theorem lift_recurrence (hl : 1 ≤ L) (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (a h : Z.G) (k : ℕ)
    (short : ∀ i ≤ k, ¬ Z.elementary a (W a h i) ∧ Z.energy a (W a h i) ≤ 10^27) :
    ∃ x y, f x = a ∧ f y = h ∧ (IsOfFinOrder x → IsConj a h → IsConj x y) ∧
      ∀ i ≤ k, f (W x y i) = W a h i ∧ Y.energy x (W x y i) ≤ L*Bounds.cutoff (10^29) := by
  have hb : 0 < (10:ℕ)^29 := by decide
  have le : 8*(10:ℝ)^27 ≤ 10*((10^29:ℕ):ℝ) := by norm_num
  have pos : 0 < L := by linarith
  have hs : (0:ℝ) < 10^27 := by norm_num
  let P := A.charts pos hb (room le_rfl) le hs (Bounds.cutoff_gap _ le_rfl)
    (A.model_lifts model) floor
  exact P.lift_string hs seg' hyp' (by norm_num)
    (A.centers pos hb (room le_rfl) le seg hyp
      ((by norm_num : 4*(10:ℝ)^8 ≤ 2*10^27).trans
        (le_mul_of_one_le_left (by positivity) hl))) a h k short

theorem cutoff_eq (t n b : ℕ) (e : n = 100000*b) :
    ((2^n*t : ℕ):ℝ) = (t:ℝ)*Bounds.cutoff b := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm,e]
  rfl

theorem lift_at_scale (u : ℕ) (B : ConeAction Y Z f (Bounds.invEps u) (10^35))
    (model : ∀ v, B.Model v r) (floor : B.LengthFloor)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (a h : Z.G) (k : ℕ)
    (short : ∀ i ≤ k, ¬ Z.elementary a (W a h i) ∧ Z.energy a (W a h i) ≤ 10^27) :
    ∃ x y, f x = a ∧ f y = h ∧ (IsOfFinOrder x → IsConj a h → IsConj x y) ∧
      ∀ i ≤ k, f (W x y i) = W a h i ∧ Y.energy x (W x y i) ≤ (Bounds.U u:ℝ) := by
  have hl : 1 ≤ (Bounds.invEps u:ℝ) :=
    le_trans (by norm_num : (1:ℝ) ≤ 10^20) (Bounds.width _)
  have eq : (Bounds.U u:ℝ) = (Bounds.invEps u:ℝ)*Bounds.cutoff (10^29) := by
    exact cutoff_eq (Bounds.invEps u) (10^34) (10^29) (by decide)
  rw [eq]
  exact B.lift_recurrence hl model floor seg hyp seg' hyp' a h k short

end Engel.ConeAction
