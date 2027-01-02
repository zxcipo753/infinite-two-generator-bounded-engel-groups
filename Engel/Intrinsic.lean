module

public import Engel.Gluing
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

/-! Intrinsic distance as the infimum of travel times at speed at most
one. Only the restriction of the curve to the closed travel interval
matters. Strong quasiconvexity is imposed on subsets of the base. -/
namespace Engel.Cone
variable {X : Type} [MetricSpace X] {D ρ : ℝ} {C : Set X} {x y z : X} {a b : ℝ}

def Travel (C : Set X) (x y : X) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ f : ℝ → X, f 0 = x ∧ f a = y ∧
    (∀ u, 0 ≤ u → u ≤ a → f u ∈ C) ∧
    ∀ u v, 0 ≤ u → u ≤ v → v ≤ a → dist (f u) (f v) ≤ v-u

noncomputable def intrinsic (C : Set X) (x y : X) := sInf {a | Travel C x y a}

theorem Travel.lower (h : Travel C x y a) : dist x y ≤ a := by
  obtain ⟨ha,f,rfl,rfl,_,hf⟩ := h
  simpa using hf 0 a le_rfl ha le_rfl

theorem Travel.reverse (h : Travel C x y a) : Travel C y x a := by
  obtain ⟨ha,f,rfl,rfl,hc,hf⟩ := h
  refine ⟨ha,fun u => f (a-u),by simp,by simp,fun u hu hu' => hc _ (by linarith) (by linarith),?_⟩
  intro u v hu huv hv
  rw [dist_comm]
  simpa only [sub_sub_sub_cancel_left] using hf (a-v) (a-u) (by linarith) (by linarith) (by linarith)

theorem Travel.join (h : Travel C x y a) (k : Travel C y z b) : Travel C x z (a+b) := by
  obtain ⟨ha,f,fx,fy,hc,hf⟩ := h
  obtain ⟨hb,g,gy,gz,hd,hg⟩ := k
  refine ⟨add_nonneg ha hb,fun u => if u ≤ a then f u else g (u-a),by simp [ha,fx],?_,?_,?_⟩
  · dsimp only
    split
    · have : b = 0 := by linarith
      subst b
      simpa only [add_zero,fy,← gy] using gz
    simpa using gz
  · intro u hu hu'
    dsimp only
    split
    · exact hc _ hu (by assumption)
    exact hd _ (by linarith) (by linarith)
  intro u v hu huv hv
  dsimp only
  by_cases hv' : v ≤ a
  · rw [ite_eq_left (huv.trans hv'),ite_eq_left hv']
    exact hf _ _ hu huv hv'
  rw [ite_eq_right hv']
  split
  next h' =>
    have h₁ := hf u a hu h' le_rfl
    have h₂ := hg 0 (v-a) le_rfl (by linarith) (by linarith)
    rw [fy] at h₁
    rw [gy] at h₂
    linarith [dist_triangle (f u) y (g (v-a))]
  next h' =>
    linarith [hg (u-a) (v-a) (by linarith) (by linarith) (by linarith)]

theorem Travel.upper (h : Travel C x y a) : intrinsic C x y ≤ a :=
  csInf_le ⟨0,fun _ he => (show Travel C x y _ from he).1⟩ h

structure Strong (D : ℝ) (C : Set X) : Prop where
  nonempty : C.Nonempty
  paths : ∀ x ∈ C, ∀ y ∈ C, ∃ a, Travel C x y a
  bound : ∀ x ∈ C, ∀ y ∈ C, intrinsic C x y ≤ dist x y + 8*D
  qc : ∀ x ∈ C, ∀ y ∈ C, ∀ z, Metric.infDist z C ≤ gp x y z + 2*D

theorem Strong.le (h : Strong D C) (hx : x ∈ C) (hy : y ∈ C) {b : ℝ}
    (hb : ∀ a, Travel C x y a → b ≤ a) : b ≤ intrinsic C x y :=
  le_csInf (h.paths x hx y hy) hb

noncomputable def strongPiece (C : Set X) (h : Strong D C) : Piece X D where
  carrier := C
  length := intrinsic C
  lower _ hx _ hy := h.le hx hy (fun _ ha => ha.lower)
  upper := h.bound
  qc x hx y hy z ε hε := by
    obtain ⟨w,hw,he⟩ := (Metric.infDist_lt_iff h.nonempty).mp
      (show Metric.infDist z C < Metric.infDist z C + ε by linarith)
    exact ⟨w,hw,he.le.trans (by linarith [h.qc x hx y hy z])⟩

theorem intrinsic_laws (h : Strong D C) : LengthLaws (strongPiece C h) := by
  constructor
  · intro x hx
    change intrinsic C x x = 0
    apply le_antisymm _ (h.le hx hx fun _ ha => ha.1)
    exact Travel.upper ⟨le_rfl,fun _ => x,rfl,rfl,fun _ _ _ => hx,
      fun _ _ _ huv _ => by rw [dist_self]; exact sub_nonneg.mpr huv⟩
  · intro x hx y hy
    exact le_antisymm (h.le hy hx fun _ ha => ha.reverse.upper)
      (h.le hx hy fun _ ha => ha.reverse.upper)
  intro x hx y hy z hz
  change intrinsic C x z ≤ intrinsic C x y + intrinsic C y z
  apply sub_le_iff_le_add'.mp
  exact h.le hy hz (fun b hb => sub_le_iff_le_add.mpr (by
    rw [add_comm]
    apply sub_le_iff_le_add.mp
    exact h.le hx hy (fun a ha => sub_le_iff_le_add.mpr (ha.join hb).upper)))

def pieces (D : ℝ) (F : Set (Set X)) (h : ∀ C ∈ F, Strong D C) : Set (Piece X D) :=
  Set.range fun C : F => strongPiece C.val (h C.val C.property)

theorem pieces_laws {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (Y : pieces D F h) : LengthLaws Y.val := by
  obtain ⟨Y,⟨C,rfl⟩⟩ := Y
  exact intrinsic_laws (h C.val C.property)

noncomputable def baseDistance (ρ D : ℝ) (F : Set (Set X)) (h : ∀ C ∈ F, Strong D C)
    (x y : X) := glued (S := pieces D F h) (ρ := ρ) (.base x) (.base y)

/-- Lemma 6.4 with the infimum over all walks in the full glued space. -/
theorem base_chords (hr : 1 ≤ ρ) (hd : 0 < D) (hs : D ≤ 1/1000)
    (hyp : Hyperbolic X D) (seg : Segments X) {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    {B : ℝ} (hb : 1 ≤ B) (hy : baseDistance ρ D F h x y ≤ B)
    (hz : dist x z + dist z y = dist x y) :
    baseDistance ρ D F h x z ≤ 4 * B :=
  glued_chord hr hd hs hyp seg (pieces_laws h) hb hy hz

end Engel.Cone
