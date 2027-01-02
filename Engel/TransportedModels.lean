module

public import Engel.EquivariantKernels
public import Engel.ModelSystems

@[expose] public section

namespace Engel.Cone.Family
open Subgroup Stage NC Bounds SemidirectProduct
variable {Y : Stage} {L ρ : ℝ} {P : Family Y L ρ} {r : Size}
  {N : P.Index → Subgroup Y.G}

theorem moved_presentation {A B : Type} [Group A] [Group B]
    {W : P.Index} (g : Y.G) (i : A →* Y.G) (q : A →* B)
    (inj : Function.Injective i) (im : i.range = P.E W)
    (eq : (P.N W).comap i = q.ker) :
    let j := (MulAut.conj g).toMonoidHom.comp i
    Function.Injective j ∧ j.range = P.E (P.shiftPiece g W) ∧
    ((P.N W).map (MulAut.conj g).toMonoidHom).comap j = q.ker := by
  refine ⟨(MulAut.conj g).injective.comp inj,?_,?_⟩
  · ext k
    constructor
    · rintro ⟨a,rfl⟩
      apply (P.move_stabilizer W g (i a)).mpr
      rw [← im]; exact ⟨_,rfl⟩
    obtain ⟨z,rfl⟩ := (MulAut.conj g).surjective k
    intro m
    have t := (P.move_stabilizer W g z).mp m
    rw [← im] at t
    obtain ⟨a,rfl⟩ := t
    exact ⟨a,rfl⟩
  rw [← eq]
  ext a
  constructor
  · rintro ⟨z,m,e⟩
    have f : z = i a := (MulAut.conj g).injective e
    exact show i a ∈ P.N W by rwa [← f]
  exact fun m => ⟨_,m,rfl⟩

theorem Transport.models (h : P.Transport N) (model : ∀ W, P.Presentation W r)
    (V : P.Index) : (reassign h).Presentation V r := by
  obtain ⟨W,g,rfl,e⟩ := h V
  obtain ⟨K,fin,α,k,norm,act,kind⟩ := model W
  refine ⟨K,fin,α,k,norm,act,?_⟩
  rcases kind with ⟨i,inj,im,ker⟩|⟨i,w,inj,im,ker,sw⟩
  · obtain ⟨a,b,c⟩ := moved_presentation (P := P) g i _ inj im ker
    refine Or.inl ⟨_,a,b,?_⟩
    change (N _).comap _ = _
    rwa [e]
  obtain ⟨a,b,c⟩ := moved_presentation (P := P) g i _ inj im ker
  let f := (MulAut.conj g).toMonoidHom
  refine Or.inr ⟨f.comp i,f w,a,b,?_,?_⟩
  · change (N _).comap _ = _
    rw [e]; exact c
  dsimp only [MonoidHom.comp_apply] at sw ⊢
  constructor
  · rw [← map_inv,← map_mul,← map_mul,sw.1]
  intro x
  simpa only [map_inv,map_mul] using congrArg f (sw.2 x)

theorem Transport.long (h : P.Transport N) (bound : P.LongCosets) :
    (reassign h).LongCosets := by
  intro V
  obtain ⟨W,g,rfl,e⟩ := h V
  intro a ha inf b hb fin m
  obtain ⟨x,rfl⟩ := (MulAut.conj g).surjective a
  obtain ⟨y,rfl⟩ := (MulAut.conj g).surjective b
  have xs := (P.move_stabilizer W g x).mp ha
  have ys := (P.move_stabilizer W g y).mp hb
  have cx : IsConj x (MulAut.conj g x) := isConj_iff.mpr ⟨g,rfl⟩
  have cy : IsConj y (MulAut.conj g y) := isConj_iff.mpr ⟨g,rfl⟩
  have rel : x*y⁻¹ ∈ P.N W := by
    change _ ∈ N _ at m
    rw [e,← map_inv,← map_mul] at m
    obtain ⟨v,hv,eq⟩ := m
    exact (show v = x*y⁻¹ from (MulAut.conj g).injective eq) ▸ hv
  obtain ⟨t,st,le⟩ := bound W x xs (fun f => inf (torsion_conj (Y := Y) f cx)) y ys
    (torsion_conj (Y := Y) fin cy.symm) rel
  exact ⟨t,stable_conjugate st cx,le⟩

variable {u : ℕ} {d : Scales} {C : Family Y (invEps u) (10^35)}

theorem equivariant_filling (geo : Geometry Y) (hyp : Hyperbolic C.upstairs.X (10^5))
    (ordinary : C.Ordinary d r) :
    ∃ Z, Nonempty (RegularStep Y Z u d r) := by
  obtain ⟨N,h,eqv⟩ := choose_kernels ordinary.models
  let Q := reassign h
  have o : Q.Ordinary d r :=
    ⟨ordinary.axes,h.models ordinary.models,h.long ordinary.long,ordinary.short,ordinary.pairs⟩
  obtain ⟨R,_,_⟩ := Q.cone_quotient geo eqv (D := 10^5) (by norm_num) (by norm_num)
    (by norm_num) hyp
  exact ⟨R.Z,⟨R.regular o⟩⟩

theorem initial_quotient {b : ℕ} (geo : Geometry Y) (hyp : Hyperbolic C.upstairs.X (10^5))
    (q : Words →* Y.G) (onto : Function.Surjective q) (nontrivial : Nontrivial Y.G)
    (short : ∀ j, Y.disp (q (FreeGroup.of j)) Y.base ≤ 2*10^31)
    (free : ∀ a : Y.G, IsOfFinOrder a → a = 1)
    (gap : ∀ a t, Y.Stable a t → 0 < t → 10^31 < t)
    (rel : ∀ j, ∃ W, q (initial j b) ∈ C.N W) (full : ∀ W, C.E W = C.N W) :
    Nonempty (Start u b) := by
  apply geometric_start geo hyp _ q onto nontrivial short free gap rel full
  have h := C.joint_lifts (full_equivariant full) (by norm_num) (by norm_num) hyp
  rwa [show (100:ℝ)*10^5 = 10^7 by norm_num] at h

end Engel.Cone.Family
