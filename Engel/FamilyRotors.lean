module

public import Engel.WindExhaustion
public import Engel.ConeFamily

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {D : ℝ} {a u v t : Y.X} {g : Y.G}

theorem turn_cut (hyp : Hyperbolic Y.X D) (hd : 0 < D) (fix : g • a = a)
    (turn : Y.disp g t = 2*dist a t) (cut : 10*D < gp t u a) (near : 10*D < gp u v a) :
    gp u (g • v) a ≤ 3*D := by
  have e : gp t (g • t) a ≤ 0 := by
    have q := Y.iso g a t
    rw [fix] at q
    unfold gp; unfold disp at turn; linarith
  have tv := gp_link hyp (le_of_lt cut) (by rw [gp_comm]; exact near.le : 10*D ≤ gp v u a)
  have gt := gp_iso g t v a
  rw [fix] at gt
  have h := gp_turn hyp e (show 0+D < gp t u a by linarith)
  exact (gp_turn hyp h (by linarith : 0+D+D < gp (g • t) (g • v) a)).trans (by linarith)

end Engel.Stage

namespace Engel.Cone.Family
open Subgroup Stage
variable {Y : Stage} {D L ρ : ℝ} (P : Family Y L ρ)

/-- Equivariance of the local subgroups, a condition on the input
pairs in Theorem 2.1. The carriers already transform by translation. -/
def Equivariant : Prop := ∀ W, ∀ g : Y.G, ∀ h ∈ P.N W,
  g*h*g⁻¹ ∈ P.N (translate P.strong P.inv g W)

noncomputable def centered (x : P.upstairs.X) : Subgroup Y.G := by
  classical
  exact if h : ∃ W, P.tip W = x then P.N h.choose else ⊥

theorem centered_tip (W : P.Index) : P.centered (P.tip W) = P.N W := by
  have e : ∃ U, P.tip U = P.tip W := ⟨W,rfl⟩
  unfold centered
  rw [dite_eq_left e]
  exact congrArg P.N (Point.apex.inj e.choose_spec)

theorem tip_move (g : P.upstairs.G) (W : P.Index) :
    g • P.tip W = P.tip (translate P.strong P.inv g W) := rfl

theorem coarse_cuts (hd : 0 < D) : Rotors.Cuts P.upstairs D := by
  intro x t lo hi
  let o : P.V := P.upstairs.base
  change t ≤ glued o x at hi
  obtain ⟨a,w,ha⟩ := exists_lt_of_csInf_lt
    (connected P.radius (pieces_laws P.strong) (pieces_nonempty P.strong) o x)
    (show glued o x < glued o x + D/2 by linarith)
  obtain ⟨z,hz,e⟩ := Walk.cut P.radius P.seg w lo (hi.trans (Walk.upper P.radius w))
    (by linarith : 0 < D/2)
  exact ⟨z,hz,show glued z x ≤ glued o x - t + D by linarith⟩

theorem directional (hd : 0 < D) (small : 10000*D < ρ)
    (hyp : Hyperbolic P.upstairs.X D) (W : P.Index) (g : P.upstairs.G) (hg : g ∈ P.N W) (ne : g ≠ 1)
    (u v : P.upstairs.X) (near : 10*D < gp u v (P.tip W)) :
    gp u (g • v) (P.tip W) ≤ 3*D := by
  have fix : g • P.tip W = P.tip W := P.kernel_le _ hg
  rcases le_total (dist (P.tip W) u) (ρ/4) with h|h
  · apply turn_cut hyp hd fix (P.half_turn W g hg ne u h) _ near
    rw [gp,dist_self]
    linarith [gp_upper u v (P.tip W)]
  obtain ⟨t,e,f⟩ := almost_radial P.radius P.seg u (P.tip W) h
  apply turn_cut hyp hd fix (P.half_turn W g hg ne t e) _ near
  change dist (show P.upstairs.X from t) u ≤ dist (P.tip W) u - ρ/4 + ρ/100 at f
  unfold gp
  linarith [dist_nonneg (x := P.tip W) (y := t)]

noncomputable def rotors (eqv : P.Equivariant) (hd : 0 < D) (small : 10000*D < ρ)
    (hyp : Hyperbolic P.upstairs.X D) : P.upstairs.Rotors D ρ where
  A := Set.range P.tip
  N := P.centered
  hyp := hyp
  delta := hd
  scale := small
  sep := by
    rintro _ ⟨U,rfl⟩ _ ⟨V,rfl⟩ h
    exact separated P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)
      (Z := V) (Y := U) (fun e => h (congrArg P.tip e.symm))
  inv := by
    rintro _ ⟨W,rfl⟩ g
    exact ⟨translate P.strong P.inv g W,(P.tip_move g W).symm⟩
  conj := by
    rintro _ ⟨W,rfl⟩ g h m
    rw [P.centered_tip] at m
    rw [P.tip_move,P.centered_tip]; exact eqv W g h m
  fix := by
    rintro _ ⟨W,rfl⟩ g m
    rw [P.centered_tip] at m
    exact P.kernel_le W m
  turn := by
    rintro _ ⟨W,rfl⟩ g m
    rw [P.centered_tip] at m
    exact P.directional hd small hyp W g m

/-- Global periodic progress for every product in the normal closure.
The only metric hypothesis beyond the input family is hyperbolicity
upstairs. There are no row or displacement assumptions. -/
theorem development (eqv : P.Equivariant) (hd : 0 < D) (small : 10000*D < ρ)
    (hyp : Hyperbolic P.upstairs.X D) : P.Development D := by
  let R := P.rotors eqv hd small hyp
  have start : R.Origin := by
    change ∀ a ∈ Set.range P.tip, 100*D ≤ dist a P.upstairs.base
    rintro _ ⟨W,rfl⟩
    have h := height_bound P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)
      (ρ := ρ) (.apex W) (.base (P.φ Y.base)) W
    simp only [height,ite_true,sub_zero] at h
    exact (by linarith : 100*D ≤ ρ).trans h
  refine ⟨hd.le,by linarith,hyp,?_⟩
  intro g hg ne out
  have t := Rotors.exhaust start (P.coarse_cuts hd) (⋃ W, (P.N W : Set Y.G)) (by
    intro k m
    obtain ⟨W,h⟩ := Set.mem_iUnion.mp m
    exact ⟨_,⟨W,rfl⟩,show k ∈ P.centered (P.tip W) by rwa [P.centered_tip]⟩) g hg
  apply t.row ne
  change ∀ a ∈ Set.range P.tip, g ∉ P.centered a
  rintro _ ⟨W,rfl⟩
  rw [P.centered_tip]; exact out W

end Engel.Cone.Family
