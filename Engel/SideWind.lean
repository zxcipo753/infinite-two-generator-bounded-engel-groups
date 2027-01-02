module

public import Engel.NearWords

@[expose] public section

namespace Engel.Stage.Rotors
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ}
  {x y u v a o : Y.X} {g : Y.G} {J : Subgroup Y.G}

theorem missing_center (ha : a ∈ R.A) (out : ¬ R.N a ≤ J) (hg : g ∈ J) :
    ¬ R.N (g⁻¹ • a) ≤ J := by
  intro le
  apply out
  intro t ht
  have e := J.mul_mem (J.mul_mem hg (le (R.conj a ha g⁻¹ t ht))) (J.inv_mem hg)
  simpa [mul_assoc] using e

theorem EndOf.far (ha : a ∈ R.A) (out : ¬ R.N a ≤ R.closeGroup x y)
    (hu : EndOf x y u) (hv : EndOf x y v) : 150*D ≤ gp u v a := by
  have e : 150*D ≤ gp x y a := by
    by_contra! h
    exact out (Near.sub ⟨ha,h⟩)
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · rw [gp,dist_self]; linarith [gp_upper v y a]
  · exact e
  · rwa [gp_comm]
  rw [gp,dist_self]; linarith [gp_upper v x a,gp_comm v x a]

theorem Mark.far (ha : a ∈ R.A) (out : ¬ R.N a ≤ R.closeGroup x y)
    (hu : R.Mark x y u) (hv : R.Mark x y v) : 148*D ≤ gp u v a := by
  have diff (b) (h : R.Mark x y b) : a ≠ b := by
    rintro rfl
    rcases h with h|h
    · have e := EndOf.far ha out h h
      simp [gp] at e
      linarith [R.delta]
    exact out h.sub
  obtain ⟨s,hs,es⟩ := hu.direction ha (diff _ hu)
  obtain ⟨t,ht,et⟩ := hv.direction ha (diff _ hv)
  have e := EndOf.far ha out ht hs
  have p : 149*D ≤ gp t u a := by
    rcases es with rfl|l
    · linarith [R.delta]
    linarith [gp_link R.hyp e (by rw [gp_comm]; linarith [R.delta] : 150*D ≤ gp u s a)]
  rcases et with rfl|l
  · rw [gp_comm]; linarith [R.delta]
  linarith [gp_link R.hyp (by rwa [gp_comm] : 149*D ≤ gp u t a)
    (by rw [gp_comm]; linarith [R.delta] : 149*D ≤ gp v t a)]

theorem Balanced.clear (h : R.Balanced J x o y)
    (ha : a ∈ R.A) (out : ¬ R.N a ≤ R.closeGroup x y)
    (hu : R.Mark x y u) (hv : R.Mark x y v) (hg : g ∈ R.closeGroup x y) :
    100*D ≤ gp u (g • v) a := by
  rcases reduce_close hg with rfl|⟨n,b,s⟩
  · rw [one_smul]; linarith [hu.far ha out hv,R.delta]
  obtain ⟨w,z,p,_,_,_,l,_,r⟩ := s.diagram h hu hv
  obtain ⟨i,hi,q⟩ := p.path.witness (by omega) a
  obtain ⟨k,hk,e,f⟩ := p.link i hi
  have t := Mark.far (R.inv _ ha k⁻¹) (missing_center ha out hk) (p.marks i hi.le) (p.marks _ hi)
  rw [← gp_iso k,smul_inv_smul,← e,← f] at t
  rw [l,r] at q
  linarith [R.delta]

/-- Start the windmill at the entire side. All rotations in its
initial group already obey the comparison by the crossing argument. -/
def Balanced.initial (h : R.Balanced J x o y) (good : ∀ g ∈ J, R.Good g) : R.Wind where
  H := R.closeGroup x y
  O := {p | ∃ k ∈ R.closeGroup x y, ∃ u, R.Mark x y u ∧ k • u = p}
  stable := by
    rintro g hg _ ⟨k,hk,u,hu,rfl⟩
    exact ⟨g*k,mul_mem hg hk,u,hu,mul_smul _ _ _⟩
  good g m := good g (h.contains m)
  clear := by
    rintro a ha out _ ⟨g,hg,u,hu,rfl⟩ _ ⟨k,hk,v,hv,rfl⟩
    rw [← gp_iso g⁻¹,inv_smul_smul,← mul_smul]
    exact h.clear (R.inv _ ha g⁻¹) (missing_center ha out hg) hu hv
      (mul_mem (inv_mem hg) hk)

end Engel.Stage.Rotors
