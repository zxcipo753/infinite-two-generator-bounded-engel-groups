module

public import Engel.RotationTrace
public import Engel.ChainWitness

@[expose] public section

namespace Engel.Stage.Rotors.Wind
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ} {W : R.Wind}
    {n : ℕ} {a b x y : Y.X} {g : Y.G}

theorem missing (ha : a ∈ R.A) (out : ¬ R.N a ≤ W.larger) (hg : g ∈ W.larger) :
    ¬ R.N (g⁻¹ • a) ≤ W.larger := by
  intro le
  apply out
  intro h m
  have e := W.larger.mul_mem (W.larger.mul_mem hg (le (R.conj a ha g⁻¹ h m)))
    (W.larger.inv_mem hg)
  simpa [mul_assoc] using e

theorem seed_far (ha : a ∈ R.A) (out : ¬ R.N a ≤ W.larger)
    (hx : W.Seed x) (hy : W.Seed y) : 178*D ≤ gp x y a := by
  have old : ¬ R.N a ≤ W.H := fun h => out (h.trans W.subgroup)
  have diff (u : Y.X) (h : W.Seed u) : a ≠ u := by
    rintro rfl
    rcases h with e|⟨v,hv,d⟩
    · exact out e.sub
    apply out
    apply New.sub
    exact ⟨ha,old,_,hv,_,hv,by rw [gp,dist_self]; linarith [R.delta]⟩
  have far (u) (hu : u ∈ W.O) (v) (hv : v ∈ W.O) : 200*D ≤ gp u v a := by
    by_contra! t
    exact out (New.sub (W := W) (a := a) ⟨ha,old,_,hu,_,hv,t⟩)
  linarith [spread ha hx hy (diff _ hx) (diff _ hy) le_rfl far]

theorem Link.far (h : W.Link x y) (ha : a ∈ R.A) (out : ¬ R.N a ≤ W.larger) :
    178*D ≤ gp x y a := by
  obtain ⟨g,hg,u,hu,v,hv,rfl,rfl⟩ := h
  have f := seed_far (R.inv a ha g⁻¹) (missing ha out hg) hu hv
  rwa [← gp_iso g,smul_inv_smul] at f

theorem hull_far (ha : a ∈ R.A) (out : ¬ R.N a ≤ W.larger)
    (hx : W.Seed x) (hy : W.Seed y) (hg : g ∈ W.larger) : 100*D ≤ gp x (g • y) a := by
  obtain ⟨_,old|⟨_,_,_,_,s⟩⟩ := words hg
  · linarith [seed_far ha out hx (hy.shift old),R.delta]
  obtain ⟨z,start,_,_,stop,broken,all⟩ := s.trace hx hy
  obtain ⟨i,hi,t⟩ := broken.witness (by omega) a
  rw [start,stop] at t
  linarith [(all i hi).far ha out,R.delta]

/-- The next invariant set is an orbit of the enlarged seed.
No assumption about the quotient or a geodesic hull is needed. -/
def advance (W : R.Wind) : R.Wind where
  H := W.larger
  O := {x | ∃ g ∈ W.larger, ∃ u, W.Seed u ∧ g • u = x}
  stable := by
    rintro g hg _ ⟨k,hk,u,hu,rfl⟩
    exact ⟨g*k,W.larger.mul_mem hg hk,_,hu,mul_smul _ _ _⟩
  good _ h := larger_good h
  clear := by
    rintro a ha out _ ⟨g,hg,u,hu,rfl⟩ _ ⟨k,hk,v,hv,rfl⟩
    rw [← gp_iso g⁻¹,inv_smul_smul,← mul_smul]
    exact hull_far (R.inv _ ha g⁻¹) (missing ha out hg) hu hv
      (W.larger.mul_mem (W.larger.inv_mem hg) hk)

theorem grow (hx : x ∈ W.O) (d : dist y x ≤ 10*D) : y ∈ W.advance.O :=
  ⟨1,one_mem _,y,Or.inr ⟨x,hx,d⟩,one_smul _ _⟩

theorem covers (ha : a ∈ R.A) (inside : a ∈ W.O) : R.N a ≤ W.H := by
  by_contra out
  have e := W.clear a ha out a inside a inside
  simp [gp] at e
  linarith [R.delta]

end Engel.Stage.Rotors.Wind
