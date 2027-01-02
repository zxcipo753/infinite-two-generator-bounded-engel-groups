module

public import Engel.OrbitWindow
public import Engel.SmallLifts

@[expose] public section

namespace Engel
namespace Stage
variable {Y Z : Stage}

theorem preimage_length {f : Y.G →* Z.G} {T : ℝ}
    (kill : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ T → IsOfFinOrder (f a))
    (a : Y.G) (ha : ¬ IsOfFinOrder (f a)) :
    ∃ t, T < t ∧ Y.Stable a t := by
  have inf : ¬ IsOfFinOrder a := by
    intro fin
    obtain ⟨n,hn,h⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    exact ha (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,h,map_one]⟩)
  obtain ⟨t,_,h⟩ := stable_exists a
  exact ⟨t,lt_of_not_ge (fun e => ha (kill _ inf t h e)),h⟩

end Stage
namespace ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ : ℝ}
    (A : ConeAction Y Z f L ρ)

theorem lift_powers {b : ℝ} (hb : 0 < b) (big : 1000*b ≤ ρ) {v : A.V}
    (ext : A.outside b (A.project v)) (g : Z.G) (k : ℕ) (hk : 0 < k)
    (small : ∀ i ≤ k, Z.disp (g^i) (A.project v) ≤ 10*b) :
    ∃ u, f u = g ∧ ∀ i ≤ k, dist v ((u^i) • v) = Z.disp (g^i) (A.project v) := by
  have one := small 1 hk
  rw [pow_one] at one
  obtain ⟨u,hu,du,_⟩ := A.preferred hb big ext g one
  refine ⟨u,hu,?_⟩
  intro i hi
  induction i with
  | zero => simp [Stage.disp]
  | succ i ih =>
    have next := small (i+1) hi
    rw [pow_succ] at next
    rw [pow_succ,pow_succ g]
    rw [A.product_lift hb big ext (u^i) u _ (by rw [map_pow,hu]; exact next),map_pow,hu]
    rw [ih (by omega),du]
    linarith [small i (by omega)]

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

include A in
/-- No line-existence hypothesis is needed for the length floor.
If the stable length is below the target, a window longer than the
possible upstairs displacement has to lift at a common point. -/
theorem length_passage (hl : 1 ≤ L) {b : ℕ} (hb : 0 < b) (big : 1000*(b:ℝ) ≤ ρ)
    {D T : ℝ} (seg : Z.Segments) (hyp : Hyperbolic Z.X D) (room : 2+4*D ≤ 10*b)
    (large : 1 < T)
    (kill : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ T → IsOfFinOrder (f a))
    (g : Z.G) (inf : ¬IsOfFinOrder g) :
    ∃ t, Z.Stable g t ∧ 1/(L*Bounds.cutoff b) ≤ t := by
  obtain ⟨t,_,h⟩ := Stage.stable_exists g
  refine ⟨t,h,?_⟩
  by_contra! small
  let M := L*Bounds.cutoff b
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hl (one_le_pow₀ (by norm_num))
  have p : 0 < M := by linarith
  let k := ⌈M⌉₊
  have lo : M ≤ k := Nat.le_ceil _
  have hi : (k:ℝ) < M+1 := Nat.ceil_lt_add_one p.le
  have hk : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (p.trans_le lo)
  obtain ⟨z,hz⟩ := Stage.power_window seg hyp h small (by change 0 ≤ 1/M; positivity) k
  have cap : (k:ℝ)*(1/M) ≤ 2 := by rw [← mul_div_assoc,div_le_iff₀ p]; linarith
  have moves (i : ℕ) (hi : i ≤ k) : Z.disp (g^i) z ≤ 10*b :=
    (hz i hi).trans ((add_le_add_left cap _).trans room)
  have hb' : 0 < (b:ℝ) := by positivity
  have ext : A.outside b z := by
    by_contra bad
    obtain ⟨F,fin,sub⟩ := A.inside hb' bad
    have e := moves 1 hk
    rw [pow_one] at e
    exact inf (NC.finite_order F g (sub _ e))
  obtain ⟨v,rfl⟩ := A.quotient.onto z
  obtain ⟨u,hu,eq⟩ := A.lift_powers hb' big ext g k hk moves
  obtain ⟨x,short⟩ := A.radial_estimate (by linarith : 0 < L) hb big v ext
  obtain ⟨w,hw,stable⟩ := Stage.preimage_length (Z := Z) kill u (by rwa [hu])
  have bound : k*w ≤ M := (Stage.stable_le (stable.pow k) x).trans
    (short _ ((eq k le_rfl).trans_le (moves k le_rfl)))
  exact (lt_mul_of_one_lt_right (p.trans_le lo) (large.trans hw)).not_ge (bound.trans lo)

end ConeAction
end Engel
