module

public import Engel.FiniteExtension

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y : Stage}

/-- A compact cover and properness give a single finite set of
representatives for all ordered pairs of bounded energy. -/
theorem bounded_pairs [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (R : ℝ) :
    ∃ S : Set (Y.G × Y.G), S.Finite ∧ ∀ a b, Y.energy a b ≤ R →
      ∃ g : Y.G, (MulAut.conj g a,MulAut.conj g b) ∈ S := by
  obtain ⟨K,hK,cov⟩ := cover
  obtain ⟨r,k⟩ := hK.isBounded.subset_closedBall Y.base
  have fin := finite_movers Y.base (R+1+2*r)
  refine ⟨_,fin.prod fin,?_⟩
  intro a b h
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty_iff_nonempty.mpr (show Nonempty Y.X from ⟨Y.base⟩))
    (show Y.energy a b < R+1 by linarith)
  obtain ⟨g,hg⟩ := cov x
  have small (u : Y.G) (hu : Y.disp u x < R+1) : Y.disp (MulAut.conj g u) Y.base ≤ R+1+2*r := by
    have e : Y.disp (MulAut.conj g u) (g • x) = Y.disp u x := by
      rw [disp,MulAut.conj_apply,mul_smul,inv_smul_smul,mul_smul,Y.iso]
      rfl
    linarith [nearby (MulAut.conj g u) (g • x) Y.base,Metric.mem_closedBall.mp (k hg)]
  exact ⟨g,small a (max_lt_iff.mp hx).1,small b (max_lt_iff.mp hx).2⟩

def pairSpan (Y : Stage) (m : ℕ) (a b : Y.G) := closure ({a,W a b m} : Set Y.G)

theorem pairSpan_map (m : ℕ) (a b g : Y.G) :
    (Y.pairSpan m a b).map (MulAut.conj g).toMonoidHom =
      Y.pairSpan m (MulAut.conj g a) (MulAut.conj g b) := by
  rw [pairSpan,MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton,map_W]
  rfl

def finiteExtension (Y : Stage) (H E : Subgroup Y.G) : Prop :=
  H ≤ E ∧ ∃ K : Subgroup Y.G, Finite K ∧ H ≤ normalizer (K : Set Y.G) ∧
    ∀ g ∈ E, ∃ k ∈ K, ∃ z ∈ H, g = k*z

theorem finiteExtension.spectrum {H E : Subgroup Y.G} (h : Y.finiteExtension H E) :
    Y.spectrum E = Y.spectrum H := by
  obtain ⟨le,K,_,norm,decomp⟩ := h
  exact finite_extension_spectrum le norm decomp

/-- The overlap hypothesis is stated on the actual thickened hulls. -/
def LargeOverlap (Y : Stage) (D L : ℝ) (U V : Set Y.X) : Prop :=
  ∃ x y, 2000*L < dist x y ∧ Metric.infDist x U ≤ 5*D ∧ Metric.infDist x V ≤ 5*D ∧
    Metric.infDist y U ≤ 5*D ∧ Metric.infDist y V ≤ 5*D

structure Candidates (Y : Stage) (D L : ℝ) (P : Set (Subgroup Y.G))
    (hull : Subgroup Y.G → Set Y.X) : Prop where
  positive : 0 < L
  delta : 0 ≤ D
  invariant : ∀ E ∈ P, ∀ g : Y.G, E.map (MulAut.conj g).toMonoidHom ∈ P
  translation : ∀ E ∈ P, (Y.spectrum E).Nonempty
  floor : ∀ E ∈ P, L < Y.systole E
  axes : ∀ g : Y.G, ∀ t, 0 < t → Y.Stable g t →
    ∃ γ, Y.AxisLine g γ ∧ ∀ E ∈ P, g ∈ E → ∀ r, γ r ∈ hull E
  overlap : ∀ E ∈ P, ∀ B ∈ P, Y.LargeOverlap D L (hull E) (hull B) →
    (E ≤ B ∨ B ≤ E) ∧ (E < B → 3/2*Y.systole B < Y.systole E)

namespace Candidates
variable {D L : ℝ} {P : Set (Subgroup Y.G)} {hull : Subgroup Y.G → Set Y.X}
    (c : Y.Candidates D L P hull) {H E B : Subgroup Y.G}

include c in
theorem shared (he : E ∈ P) (hb : B ∈ P) (a : H ≤ E) (b : H ≤ B)
    (ne : (Y.spectrum H).Nonempty) : Y.LargeOverlap D L (hull E) (hull B) := by
  obtain ⟨t,ht,g,hg,st⟩ := ne
  obtain ⟨γ,line,inside⟩ := c.axes g t ht st
  have near (F) (hf : F ∈ P) (mem : g ∈ F) (r) : Metric.infDist (γ r) (hull F) ≤ 5*D := by
    have m := Metric.infDist_le_dist_of_mem (x := γ r) (inside F hf mem r)
    rw [dist_self] at m
    linarith [c.delta]
  refine ⟨γ (2001*L),γ 0,?_,near E he (a hg) _,near B hb (b hg) _,
    near E he (a hg) _,near B hb (b hg) _⟩
  rw [line.1,sub_zero,abs_of_nonneg (by linarith [c.positive] : 0 ≤ 2001*L)]
  linarith [c.positive]

include c in
theorem unique (he : E ∈ P) (hb : B ∈ P) (a : H ≤ E) (b : H ≤ B)
    (e : Y.spectrum E = Y.spectrum H) (f : Y.spectrum B = Y.spectrum H) : E = B := by
  have ne := c.translation E he
  rw [e] at ne
  have sym : Y.systole E = Y.systole B := congrArg sInf (e.trans f.symm)
  obtain ⟨test,r⟩ := c.overlap E he B hb (c.shared he hb a b ne)
  by_contra hn
  rcases test with t|t
  · linarith [r (lt_of_le_of_ne t hn),c.floor E he,c.positive]
  have r' := (c.overlap B hb E he (c.shared hb he b a ne)).2 (lt_of_le_of_ne t (Ne.symm hn))
  linarith [c.floor E he,c.positive,r']

end Candidates
end Engel.Stage
