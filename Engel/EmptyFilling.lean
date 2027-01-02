module

public import Engel.ScaledStage

@[expose] public section

namespace Engel.Stage
open Real
variable {Y : Stage} {L : ℝ}

def scaleMap (Y : Stage) {L : ℝ} (hl : 0 < L) : Y.G →* (Y.scaled hl).G := MonoidHom.id _

@[instance_reducible]
def scaledAction (Y : Stage) {L : ℝ} (hl : 0 < L) :
    MulAction Y.G (Y.scaled hl).X := Y.act

attribute [local instance] scaledAction

theorem identity_kernel (hl : 0 < L) (k : (Y.scaleMap hl).ker) (x : (Y.scaled hl).X) :
    k • x = x := by
  change k.val • x = x
  rw [show k.val = 1 from k.property,one_smul]

noncomputable def emptyCone (Y : Stage) {L : ℝ} (hl : 0 < L) :
    ConeAction Y (Y.scaled hl) (Y.scaleMap hl) L (10^35) where
  V := (Y.scaled hl).X
  metric := (Y.scaled hl).metric
  act := Y.scaledAction hl
  iso := (Y.scaled hl).iso
  project := id
  quotient := {
    onto := Function.surjective_id
    iso := fun k x y => (Y.scaled hl).iso k.val x y
    orbit := identity_kernel hl
    lower := fun x y b => ⟨fun h j => by rw [identity_kernel]; exact h,
      fun h => by simpa only [id_eq,one_smul] using h 1⟩ }
  equiv := fun _ _ => rfl
  epi := Function.surjective_id
  fibers := fun _ _ eq => ⟨1,rfl,by rw [one_smul]; exact eq⟩
  apex := ∅
  invariant := fun _ _ h => h.elim
  apart := fun _ h => h.elim
  kernel := fun _ _ _ _ _ hk hn => (hn hk).elim
  base := Y.toScaled hl
  action := fun _ _ => rfl
  rim := fun _ _ h => h.elim
  radial := fun x => .inl ((Y.toScaled hl).surjective x)
  short := fun x y => (scaled_distance hl x y).symm.le
  comparison := by
    intro x y _
    rw [scaled_distance hl x y]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have nn : 0 ≤ dist (Y.toScaled hl x) (Y.toScaled hl y) := dist_nonneg
    nlinarith [self_le_sinh_iff.mpr (div_nonneg nn (by norm_num : (0:ℝ) ≤ 2)),pi_gt_three]

theorem empty_nodes (hl : 0 < L) : IsEmpty (Y.emptyCone hl).nodes := by
  constructor
  rintro ⟨_,_,h,_⟩
  exact h.elim

theorem empty_chords (hl : 0 < L) : (Y.emptyCone hl).Chords := by
  intro x y z B hb small on
  change dist (Y.toScaled hl x) (Y.toScaled hl y) ≤ B at small
  change dist (Y.toScaled hl x) (Y.toScaled hl z) ≤ 4*B
  apply le_of_mul_le_mul_left _ hl
  rw [← scaled_distance]
  have s := mul_le_mul_of_nonneg_left small hl.le
  rw [← scaled_distance] at s
  linarith [show 0 ≤ dist z y from dist_nonneg,mul_nonneg hl.le (show 0 ≤ B by linarith)]

theorem empty_old (hl : 0 < L) (F : Subgroup (Y.scaled hl).G) (fin : Finite F) :
    Old (Y.scaleMap hl) F := ⟨F,fin,fun x hx => ⟨x,hx,rfl⟩⟩

theorem empty_hyp (hl : 0 < L) (big : 1 ≤ L) (hyp : Hyperbolic Y.X (10^8)) :
    Hyperbolic (Y.scaled hl).X (10^8) := by
  have cmp : (10:ℝ)^8/L ≤ 10^8 := div_le_self (by norm_num) big
  intro x y z o
  exact le_trans (sub_le_sub_left cmp _) (scale_hyperbolic hl hyp x y z o)

end Engel.Stage

namespace Engel
open NC Bounds

/-- Passage with the actual scaled metric and the identity epimorphism.
The two exclusions are precisely the empty selection conditions. -/
theorem empty_filling {Y : Stage} [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    {r : Size} {u : ℕ} (cls : r.c = c u) (old : Retained Y u r)
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (q : Words →* Y.G) (gen : Function.Surjective q)
    (noShort : ∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → 10^31 < t)
    (d : Scales) (noPair : ∀ a b, IsOfFinOrder a → IsOfFinOrder b →
      d.ell ≤ Y.energy a b → Y.energy a b ≤ 3*d.ell → False) :
    ∃ (Z : Stage) (f : Y.G →* Z.G) (A : ConeAction Y Z f (invEps u) (10^35)),
      ProperSpace Z.X ∧ ProperlyDiscontinuousSMul Z.G Z.X ∧ Z.CompactCover ∧ Z.Segments ∧
      Hyperbolic Z.X (10^8) ∧ A.project (A.base Y.base) = Z.base ∧ Function.Injective f ∧
      IsEmpty A.nodes ∧ A.Chords ∧ A.Radii ∧ A.ConeAxes ∧
      (∀ v, A.StabilizerInput v r) ∧ A.LengthFloor ∧ Retained Z u r ∧
      (∀ F : Subgroup Z.G, Finite F → Old f F) ∧
      (∀ a, ¬ IsOfFinOrder a → ∀ t, Y.Stable a t → t ≤ 10^31 → IsOfFinOrder (f a)) ∧
      (∀ a b, IsOfFinOrder a → IsOfFinOrder b → d.ell ≤ Y.energy a b →
        Y.energy a b ≤ 3*d.ell → ∃ v : A.nodes, f a • v.val = v.val ∧ f (W a b d.m) • v.val = v.val) ∧
      (∀ g : Z.G, ¬ IsOfFinOrder g → ∃ t, Z.Stable g t ∧ 1/((invEps u:ℝ)*cutoff (10^15)) ≤ t) ∧
      (∀ g x, Z.disp g x ≤ Z.disp (g^2) x + 10*10^20) := by
  have big := finite_scale u
  have hl : 0 < (invEps u:ℝ) := by linarith
  let Z := Y.scaled hl
  let f := Y.scaleMap hl
  let A := Y.emptyCone hl
  have empty : IsEmpty A.nodes := Stage.empty_nodes hl
  obtain ⟨proper,disc,cov⟩ := Stage.scale_proper hl cover
  have se := Stage.scale_segments hl seg
  have hy := Stage.empty_hyp hl (by linarith) hyp
  have rad : A.Radii := fun v => (empty.false v).elim
  have ax : A.ConeAxes := fun v => (empty.false v).elim
  have stab : ∀ v, A.StabilizerInput v r := fun v => (empty.false v).elim
  have floor : A.LengthFloor := fun v => (empty.false v).elim
  have ch : A.Chords := Stage.empty_chords hl
  have ret := old.advance cls A cover seg hyp cov se hy ch (.inr ⟨rad,ax,stab,floor⟩)
    (f.comp q) (A.epi.comp gen)
  have kill (a) (ha : ¬ IsOfFinOrder a) (t) (st : Y.Stable a t) (le : t ≤ 10^31) :
      IsOfFinOrder (f a) := ((noShort a ha t st).not_ge le).elim
  have model : ∀ v, A.Model v r := fun v => (empty.false v).elim
  have sq := A.restore_squares big ch rad ax seg hyp old.width old.finite cov se hy ret.width
    model floor ret.history
  refine ⟨Z,f,A,proper,disc,cov,se,hy,rfl,Function.injective_id,empty,ch,rad,ax,stab,floor,ret,
    Stage.empty_old hl,kill,fun a b ha hb l u => (noPair a b ha hb l u).elim,
    A.restore_length se hy kill,?_⟩
  intro g
  rcases sq g with k|⟨_,v,_⟩
  · exact k
  exact (empty.false v).elim

end Engel
