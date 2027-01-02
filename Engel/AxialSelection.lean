module

public import Engel.AxialHull

@[expose] public section

namespace Engel
open Subgroup

theorem powerGroup_image {G : Type} [Group G] (g a : G) :
    (powerGroup g).map (MulAut.conj a).toMonoidHom = powerGroup (MulAut.conj a g) := by
  have mem (x) : MulAut.conj a x ∈ powerGroup (MulAut.conj a g) ↔ x ∈ powerGroup g := by
    have e (i j : ℤ) : MulAut.conj (MulAut.conj a x) (MulAut.conj a g ^ i) =
        MulAut.conj a g ^ j ↔ MulAut.conj x (g^i) = g^j := by
      rw [← map_zpow,← map_zpow,MulAut.conj_apply (MulAut.conj a x),← map_inv,← map_mul,
        ← map_mul,(MulAut.conj a).injective.eq_iff,MulAut.conj_apply]
    constructor
    · rintro ⟨i,j,u,v,h⟩
      exact ⟨i,j,u,v,(e i j).mp h⟩
    rintro ⟨i,j,u,v,h⟩
    exact ⟨i,j,u,v,(e i j).mpr h⟩
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem x).mpr hx
  obtain ⟨x,rfl⟩ := (MulAut.conj a).surjective y
  exact fun h => ⟨x,(mem x).mp h,rfl⟩

namespace Stage
open Cone Metric
variable {Y : Stage} {D T A : ℝ} {g h : Y.G}

def Axials (Y : Stage) (T : ℝ) : Set (Subgroup Y.G) :=
  {E | ∃ g t, 0 < t ∧ Y.Stable g t ∧ t ≤ T ∧ E = powerGroup g}

theorem axial_invariant {E : Subgroup Y.G} (he : E ∈ Y.Axials T) (a : Y.G) :
    E.map (MulAut.conj a).toMonoidHom ∈ Y.Axials T := by
  obtain ⟨g,t,pos,st,le,rfl⟩ := he
  exact ⟨_,t,pos,stable_conjugate st (isConj_iff.mpr ⟨a,rfl⟩),le,powerGroup_image g a⟩

variable [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
include cover seg hyp hd

theorem axial_orbits (T : ℝ) :
    ∃ S : Set (Subgroup Y.G), S.Finite ∧ S ⊆ Y.Axials T ∧
      ∀ E ∈ Y.Axials T, ∃ a : Y.G, E.map (MulAut.conj a).toMonoidHom ∈ S := by
  obtain ⟨S,fin,all⟩ := bounded_pairs cover (T+48*D)
  let f := fun p : Y.G × Y.G => powerGroup p.1
  refine ⟨f '' S ∩ Y.Axials T,(fin.image f).inter_of_left _,Set.inter_subset_right,?_⟩
  rintro _ ⟨g,t,pos,st,le,rfl⟩
  obtain ⟨γ,axis⟩ := axis_exists cover seg hyp hd (stable_infinite st pos)
  have bound := axis_move hyp hd axis st pos.le 0
  obtain ⟨a,ha⟩ := all g g ((Y.energy_le g g (γ 0)).trans (by rw [max_self]; linarith))
  exact ⟨a,⟨_,ha,(powerGroup_image g a).symm⟩,
    axial_invariant (show powerGroup g ∈ Y.Axials T from ⟨g,t,pos,st,le,rfl⟩) a⟩

theorem axial_equal (ig : ¬ IsOfFinOrder g) (ih : ¬ IsOfFinOrder h)
    (vc : Group.IsVirtuallyCyclic (closure ({g,h} : Set Y.G))) : powerGroup g = powerGroup h := by
  have a : g ∈ closure ({g,h} : Set Y.G) := subset_closure (Set.mem_insert _ _)
  have b : h ∈ closure ({g,h} : Set Y.G) := subset_closure (Set.mem_insert_of_mem _ rfl)
  exact le_antisymm
    (powerGroup_maximal (powerGroup_cyclic cover seg hyp hd ig) ih (powerGroup_maximal vc ig a b))
    (powerGroup_maximal (powerGroup_cyclic cover seg hyp hd ih) ig (powerGroup_maximal vc ih b a))

/-- The axial-axial part of the overlap test on actual thickened
hulls, at the displacement threshold used in Section 8. -/
theorem axial_overlap (bound : Y.DisplacementBound (2*T+10^6*D) A)
    {E F : Subgroup Y.G} (he : E ∈ Y.Axials T) (hf : F ∈ Y.Axials T) (ne : E ≠ F)
    {x y : Y.X} (hx : infDist x (Y.orbitHull D E) ≤ 5*D)
    (hy : infDist y (Y.orbitHull D E) ≤ 5*D)
    (kx : infDist x (Y.orbitHull D F) ≤ 5*D) (ky : infDist y (Y.orbitHull D F) ≤ 5*D) :
    dist x y ≤ A := by
  have small {g : Y.G} {t : ℝ} (pos : 0 < t) (st : Y.Stable g t) (le : t ≤ T)
      {w : Y.X} (hw : infDist w (Y.orbitHull D (powerGroup g)) ≤ 5*D) :
      Y.disp g w ≤ 2*T+10^6*D := by
    have ig := stable_infinite st pos
    obtain ⟨_,axis⟩ := axis_exists cover seg hyp hd ig
    linarith [axial_move cover seg hyp hd ig axis st pos.le hw]
  obtain ⟨g,t,pt,st,lt,rfl⟩ := he
  obtain ⟨h,u,pu,su,lu,rfl⟩ := hf
  apply bound {g,h} (fun vc => ne (axial_equal cover seg hyp hd (stable_infinite st pt)
    (stable_infinite su pu) vc)) x y
  rintro _ (rfl|rfl)
  · exact ⟨small pt st lt hx,small pt st lt hy⟩
  exact ⟨small pu su lu kx,small pu su lu ky⟩

end Stage
end Engel
