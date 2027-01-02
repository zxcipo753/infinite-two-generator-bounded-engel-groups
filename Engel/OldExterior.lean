module

public import Engel.BaseControl

@[expose] public section

namespace Engel
open Subgroup

/-- The generator form of (12). The bound d may be any nonnegative
upper bound on the movements of the generators. -/
def Stage.FiniteControl (Y : Stage) : Prop :=
  ∀ S : Set Y.G, Finite (closure S) → ∀ x : Y.X, ∀ d : ℝ, 0 ≤ d →
    (∀ g ∈ S, Y.disp g x ≤ d) → ∀ g ∈ closure S, Y.disp g x ≤ d + 3*10^35

namespace Stage
variable {Y : Stage} {D d e : ℝ}

theorem approach (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {S : Set Y.G} {x y : Y.X} (nn : 0 ≤ d) (he : 0 ≤ e)
    (hx : ∀ a ∈ S, Y.disp a x ≤ d) (hy : ∀ a ∈ S, Y.disp a y ≤ e) :
    ∃ w, dist x w ≤ d/2+e+10*D ∧ dist x w + dist w y = dist x y ∧
      ∀ g ∈ S, Y.disp g w ≤ 3*e+4*D := by
  obtain ⟨w,_,hw,hy'⟩ := seg x y (min (d/2+e+10*D) (dist x y))
    (le_min (by positivity) dist_nonneg) (min_le_right _ _)
  exact ⟨w,hw.trans_le (min_le_left _ _),by linarith,
    toward_center hyp hd he S hx hy (by linarith) hw⟩

theorem center_turn (hyp : Hyperbolic Y.X D) {x y w : Y.X} (g : Y.G)
    (hy : Y.disp g y ≤ 4*D) (far : dist x w ≤ Y.disp g x/2+4*D+10*D)
    (on : dist x w + dist w y = dist x y) (hd : 0 < D) :
    gp x (g • x) w ≤ 20*D := by
  have a : dist x w - 16*D ≤ gp (g • x) y x := by
    unfold gp
    unfold disp at hy far
    linarith [dist_triangle (g • x) (g • y) y,Y.iso g x y,dist_comm y (g • y)]
  have b : dist x w - 16*D ≤ gp w y x := by unfold gp; linarith
  have h := gp_link hyp a b
  unfold gp at h ⊢
  linarith [dist_comm w x,dist_comm w (g • x)]

theorem max_generator {S : Set Y.G} (fin : Finite (closure S)) (nonempty : S.Nonempty)
    (x : Y.X) : ∃ g ∈ S, ∀ a ∈ S, Y.disp a x ≤ Y.disp g x := by
  have : Finite S := Finite.of_injective
    (fun a : S => (⟨a.val,subset_closure a.property⟩ : closure S))
    (fun _ _ e => Subtype.ext (congrArg (fun a : closure S => a.val) e))
  let := Fintype.ofFinite S
  have : Nonempty S := nonempty.to_subtype
  obtain ⟨a,_,h⟩ := Finset.univ.exists_max_image (fun g : S => Y.disp g.val x)
    Finset.univ_nonempty
  exact ⟨a.val,a.property,fun g hg => h ⟨g,hg⟩ (Finset.mem_univ _)⟩

end Stage

namespace Bounds
set_option exponentiation.threshold 2048

theorem finite_scale (u : ℕ) : 10^36 ≤ (invEps u:ℝ) := by
  exact_mod_cast (show (10:ℕ)^36 ≤ invEps u from
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 36 ≤ 1010)).trans
      (Nat.le_mul_of_pos_right _ (length_pos u)))

end Bounds

namespace ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} (A : ConeAction Y Z f L (10^35))

theorem finite_base (hl : 10^36 ≤ L) (ch : A.Chords)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (ctrl : Y.FiniteControl)
    {T : Set Y.G} (fin : Finite (closure T)) (x : Y.X)
    (move : ∀ g ∈ T, dist (A.base x) (A.base (g • x)) ≤ 300*10^15) :
    ∀ g ∈ closure T, dist (A.base x) (A.base (g • x)) ≤ 2700*10^15 := by
  by_cases ne : T.Nonempty
  · obtain ⟨a,ha,h⟩ := Stage.max_generator fin ne x
    obtain ⟨y,hy⟩ := Stage.finite_center seg hyp _ fin
    obtain ⟨w,d,on,m⟩ := Stage.approach seg hyp (by norm_num) (d := Y.disp a x)
      dist_nonneg (by norm_num : (0:ℝ) ≤ 4*10^8) h (fun g hg => hy _ (subset_closure hg))
    have near := A.chord_near (by linarith) ch seg hyp (move _ ha)
      ((Stage.center_turn hyp a (hy _ (subset_closure ha)) d on (by norm_num)).trans (by norm_num))
    intro g hg
    have b := ctrl T fin w _ (by norm_num) m g hg
    have u : dist (A.base w) (A.base (g • w)) ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < L by linarith)
      unfold Stage.disp at b
      linarith [A.short w (g • w)]
    rw [A.action] at u ⊢
    linarith [dist_triangle (A.base x) (A.base w) (g • A.base x),
      dist_triangle (A.base w) (g • A.base w) (g • A.base x),
      A.iso g (A.base w) (A.base x),dist_comm (A.base w) (A.base x)]
  rw [Set.not_nonempty_iff_eq_empty.mp ne,Subgroup.closure_empty]
  intro g hg
  rw [mem_bot.mp hg,one_smul,dist_self]
  norm_num

variable [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X] {r : NC.Size}

theorem old_exterior (hl : 10^36 ≤ L) (ch : A.Chords)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8)) (ctrl : Y.FiniteControl)
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (model : ∀ v, A.Model v r) (floor : A.LengthFloor)
    {S : Set Z.G} (old : Old f (closure S)) (z : Z.X) (ext : A.outside (10^15) z)
    (move : ∀ g ∈ S, Z.disp g z ≤ 10^15) :
    ∀ g ∈ closure S, Z.disp g z ≤ 3000*10^15 := by
  obtain ⟨v,rfl⟩ := A.quotient.onto z
  obtain ⟨K,fin,sub⟩ := old
  let T : Set Y.G := {g | g ∈ K ∧ f g ∈ S}
  have ft : Finite (closure T) := Finite.of_injective _ (inclusion_injective
    (show closure T ≤ K from (closure_le _).mpr fun _ h => h.1))
  have ext' : A.outside ((10^15:ℕ):ℝ) (A.project v) := by rw [Nat.cast_pow,Nat.cast_ofNat]; exact ext
  obtain ⟨l,hlift,fin',_⟩ := A.lift_generators (by linarith) le_rfl (by decide) model floor
    seg hyp seg' hyp' T ft v ext' (fun g hg => (move _ hg.2).trans (by norm_num))
  have sur : S ⊆ f '' Set.range l := by
    intro g hg
    obtain ⟨a,ha,eq⟩ := sub (subset_closure hg)
    let u : T := ⟨a,ha,eq.symm ▸ hg⟩
    exact ⟨_,⟨u,rfl⟩,(hlift u).1.trans eq⟩
  have inc : closure S ≤ (closure (Set.range l)).map f := by
    rw [MonoidHom.map_closure]; exact closure_mono sur
  obtain ⟨x,hx⟩ := A.radial_near (by norm_num : (0:ℝ) ≤ 10^15) v ext
  have base := A.finite_base hl ch seg hyp ctrl fin' x (by
    rintro _ ⟨a,rfl⟩
    apply A.radial_move hx _ (by norm_num)
    rw [(hlift a).2]
    exact (move _ a.property.2).trans (by norm_num))
  intro g hg
  obtain ⟨a,ha,rfl⟩ := inc hg
  unfold Stage.disp
  rw [← A.equiv]
  apply (Cone.quotient_short A.quotient _ _).trans
  have b := base a ha
  rw [A.action] at b
  linarith [dist_triangle v (A.base x) (a • v),dist_triangle (A.base x) (a • A.base x) (a • v),
    A.iso a (A.base x) v,dist_comm v (A.base x)]

end ConeAction
end Engel
