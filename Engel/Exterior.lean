module

public import Engel.Stages

@[expose] public section

namespace Engel
open Subgroup

variable {Y Z : Stage} {s U D : ℝ} {f : Y.G →* Z.G}

/-- Local metric and action data on the exterior of the cone-off.
The upstairs action is on the cone-off before dividing by the kernel,
and Y is the original unscaled base. -/
structure Exterior (Y Z : Stage) (f : Y.G →* Z.G) (s U : ℝ) where
  V : Type
  metric : MetricSpace V
  act : MulAction Y.G V
  iso : ∀ (g : Y.G) (v w : V), dist (g • v) (g • w) = dist v w
  project : V → Z.X
  onto : Function.Surjective project
  equiv : ∀ g v, project (g • v) = f g • project v
  epi : Function.Surjective f
  fiber : ∀ v w, project v = project w → ∃ k, f k = 1 ∧ k • v = w
  exterior : Z.X → Prop
  interior : ∀ x, ¬ exterior x → ∃ F : Subgroup Z.G, Finite F ∧
    ∀ a, Z.disp a x ≤ 8*s → a ∈ F
  ball : ∀ v, exterior (project v) → ∀ y, dist (project v) y ≤ 8*s →
    ∃ w, project w = y ∧ dist v w = dist (project v) y
  separation : ∀ v, exterior (project v) → ∀ k, f k = 1 → k ≠ 1 → 30*s ≤ dist v (k • v)
  radial : ∀ v, exterior (project v) → ∃ u : Y.X, ∀ g, dist v (g • v) ≤ 8*s → Y.disp g u ≤ U

attribute [instance] Exterior.metric Exterior.act

namespace Exterior
variable (C : Exterior Y Z f s U)

theorem outside {a b : Z.G} (ne : ¬ Z.elementary a b) {x : Z.X}
    (ha : Z.disp a x ≤ 8*s) (hb : Z.disp b x ≤ 8*s) : C.exterior x := by
  by_contra hn
  obtain ⟨F,hF,h⟩ := C.interior x hn
  have le : closure ({a,b} : Set Z.G) ≤ F := by
    rw [closure_le]
    rintro _ (rfl|h')
    · exact h _ ha
    · obtain rfl : _ = b := h'
      exact h _ hb
  exact ne (Group.IsVirtuallyCyclic.of_injective _ (inclusion_injective le))

theorem small (v : C.V) (hv : C.exterior (C.project v)) (a : Z.G)
    (ha : Z.disp a (C.project v) ≤ 8*s) :
    ∃ A, f A = a ∧ dist v (A • v) = Z.disp a (C.project v) := by
  obtain ⟨g,rfl⟩ := C.epi a
  obtain ⟨w,hw,he⟩ := C.ball v hv _ ha
  obtain ⟨k,hk,e⟩ := C.fiber (g • v) w ((C.equiv _ _).trans hw.symm)
  exact ⟨k*g,by rw [map_mul,hk,one_mul],by rw [mul_smul,e]; exact he⟩

theorem unique (hs : 0 < s) (v : C.V) (hv : C.exterior (C.project v)) (g : Y.G)
    (h : Z.disp (f g) (C.project v) ≤ 8*s) (h' : dist v (g • v) ≤ 16*s) :
    dist v (g • v) = Z.disp (f g) (C.project v) := by
  obtain ⟨a,ha,he⟩ := C.small v hv _ h
  suffices a = g by rwa [this] at he
  by_contra hn
  have sep := C.separation v hv (a⁻¹*g) (by rw [map_mul,map_inv,ha,inv_mul_cancel])
    (fun e => hn (inv_mul_eq_one.mp e))
  rw [← C.iso a,← mul_smul,mul_inv_cancel_left] at sep
  linarith [dist_triangle (a • v) v (g • v),dist_comm v (a • v)]

/-- Continue the *same* two lifts across an arbitrary chord by taking
steps of at most s. The displacement tests refer to the original chord,
so their additive error never accumulates. -/
theorem along (hs : 0 < s) (seg : Z.Segments) (A B : Y.G)
    (v : C.V) (y : Z.X)
    (ha : dist v (A • v) ≤ 8*s) (hb : dist v (B • v) ≤ 8*s)
    (good : ∀ z, dist (C.project v) z + dist z y = dist (C.project v) y →
      C.exterior z ∧ Z.disp (f A) z ≤ 8*s ∧ Z.disp (f B) z ≤ 8*s) :
    ∃ w, C.project w = y ∧ dist w (A • w) = Z.disp (f A) y ∧
      dist w (B • w) = Z.disp (f B) y := by
  obtain ⟨n,hn⟩ := exists_nat_gt (dist (C.project v) y / s)
  suffices aux : ∀ m : ℕ, ∀ u : C.V,
      dist (C.project v) (C.project u) + dist (C.project u) y = dist (C.project v) y →
      dist (C.project u) y ≤ m*s → dist u (A • u) ≤ 8*s → dist u (B • u) ≤ 8*s →
      ∃ w, C.project w = y ∧ dist w (A • w) = Z.disp (f A) y ∧
        dist w (B • w) = Z.disp (f B) y from
    aux n v (by simp) ((div_lt_iff₀ hs).mp hn).le ha hb
  intro m
  induction m with
  | zero =>
    intro u hu hd h₁ h₂
    simp only [Nat.cast_zero,zero_mul] at hd
    obtain rfl := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
    obtain ⟨e,p,q⟩ := good _ hu
    exact ⟨u,rfl,C.unique hs u e A p (by linarith),C.unique hs u e B q (by linarith)⟩
  | succ m ih =>
    intro u hu hd h₁ h₂
    let r := min s (dist (C.project u) y)
    obtain ⟨x,_,hx,hx'⟩ := seg (C.project u) y r
      (le_min hs.le dist_nonneg) (min_le_right _ _)
    have hr : r ≤ s := min_le_left _ _
    have hxy : dist (C.project v) x + dist x y = dist (C.project v) y := by
      linarith [dist_triangle (C.project v) x y,dist_triangle (C.project v) (C.project u) x]
    obtain ⟨w,hw,dw⟩ := C.ball u (good _ hu).1 x (by linarith)
    obtain ⟨e,p,q⟩ := good _ hxy
    rw [← hw] at e p q
    have step (g : Y.G) (hm : dist u (g • u) ≤ 8*s) (hp : Z.disp (f g) (C.project w) ≤ 8*s) :
        dist w (g • w) ≤ 8*s := by
      apply le_trans (C.unique hs w e g hp ?_).le hp
      linarith [dist_triangle w u (g • w),dist_triangle u (g • u) (g • w),C.iso g u w,dist_comm w u]
    apply ih w (by rwa [hw]) _ (step A h₁ p) (step B h₂ q)
    rw [hw,hx']
    rw [Nat.cast_succ] at hd
    unfold r
    rcases le_total s (dist (C.project u) y) with h|h
    · rw [min_eq_left h]; linarith
    rw [min_eq_right h,sub_self]
    positivity

end Exterior

theorem Stage.segment_move (hyp : Hyperbolic Z.X D) (g : Z.G) (x y z : Z.X)
    (e : dist x z + dist z y = dist x y) {r : ℝ}
    (hx : Z.disp g x ≤ r) (hy : Z.disp g y ≤ r) : Z.disp g z ≤ r + 2*D := by
  have h := hyp x y (g • z) z
  unfold Stage.disp at *
  unfold gp at h
  have a := dist_triangle x (g • x) (g • z)
  have b := dist_triangle y (g • y) (g • z)
  rw [Z.iso] at a b
  rcases le_total (dist z x + dist z (g • z) - dist x (g • z))
      (dist z y + dist z (g • z) - dist y (g • z)) with l|l
  · rw [min_eq_left (by linarith)] at h
    linarith [dist_comm z x]
  rw [min_eq_right (by linarith)] at h
  linarith [dist_comm z x,dist_comm z y]

end Engel
