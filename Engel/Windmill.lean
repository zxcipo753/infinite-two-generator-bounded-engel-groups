module

public import Engel.PeriodicRow
public import Engel.Cone

@[expose] public section

namespace Engel.Stage
open Subgroup
variable {Y : Stage} {D ρ : ℝ}

/-- Pointed rotation groups. The directional estimate only needs the
incoming and unrotated outgoing rays to agree for more than 10D. -/
structure Rotors (Y : Stage) (D ρ : ℝ) where
  A : Set Y.X
  N : Y.X → Subgroup Y.G
  hyp : Hyperbolic Y.X D
  delta : 0 < D
  scale : 10000*D < ρ
  sep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2*ρ ≤ dist x y
  inv : ∀ x ∈ A, ∀ g : Y.G, g • x ∈ A
  conj : ∀ x ∈ A, ∀ g : Y.G, ∀ h ∈ N x, g*h*g⁻¹ ∈ N (g • x)
  fix : ∀ x ∈ A, ∀ g ∈ N x, g • x = x
  turn : ∀ x ∈ A, ∀ g ∈ N x, g ≠ 1 → ∀ u v, 10*D < gp u v x → gp u (g • v) x ≤ 3*D

namespace Rotors
variable (R : Y.Rotors D ρ)

def Good (g : Y.G) : Prop :=
  g = 1 ∨ (∃ a ∈ R.A, g ∈ R.N a) ∨
    ∃ a : Y.X, ρ ≤ Y.disp g a ∧ gp (g⁻¹ • a) (g • a) a ≤ 10*D

structure Wind (R : Y.Rotors D ρ) where
  H : Subgroup Y.G
  O : Set Y.X
  stable : ∀ g ∈ H, ∀ x ∈ O, g • x ∈ O
  good : ∀ g ∈ H, R.Good g
  clear : ∀ a ∈ R.A, ¬ R.N a ≤ H → ∀ u ∈ O, ∀ v ∈ O, 100*D ≤ gp u v a

variable {R} {g h : Y.G} {a b x y : Y.X}

theorem Good.transport (e : R.Good g) (k : Y.G) : R.Good (k*g*k⁻¹) := by
  rcases e with rfl|⟨t,ht,m⟩|⟨t,l,p⟩
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl ⟨_,R.inv _ ht k,R.conj _ ht k _ m⟩)
  refine Or.inr (Or.inr ⟨k • t,?_,?_⟩)
  · rw [disp,mul_smul,inv_smul_smul,mul_smul,Y.iso]; exact l
  rw [mul_inv_rev,mul_inv_rev,inv_inv,mul_smul,mul_smul,inv_smul_smul,
    mul_smul,inv_smul_smul,mul_smul,gp_iso]
  exact p

theorem Good.row (e : R.Good g) (ne : g ≠ 1) (out : ∀ a ∈ R.A, g ∉ R.N a) :
    ∃ (k : ℕ) (q l b : ℝ), ρ/5 ≤ k*(l-2*(q+D)) ∧
      Nonempty (Y.PeriodicRow g k D q l b) := by
  rcases e with h|⟨u,hu,t⟩|⟨u,du,p⟩
  · exact (ne h).elim
  · exact (out u hu t).elim
  have hd := R.delta
  have high := R.scale
  refine ⟨1,10*D,ρ,Y.disp g u,by norm_num; linarith,
    ⟨⟨fun n => g^n • u,by decide,by simp,?_,?_,by linarith,by linarith⟩⟩⟩
  · intro i
    rw [← gp_iso (g^(i+1))] at p
    rw [← mul_smul,pow_succ g i,mul_inv_cancel_right,← mul_smul,← pow_succ,← pow_succ] at p
    exact p
  intro i
  rw [pow_succ,mul_smul,Y.iso]
  exact ⟨du,le_rfl⟩

theorem Good.fixed (e : R.Good g) (ha : a ∈ R.A) (fix : g • a = a) : g ∈ R.N a := by
  rcases e with rfl|⟨u,hu,t⟩|⟨u,du,p⟩
  · exact one_mem _
  · by_cases eq : a = u
    · rwa [eq]
    by_cases ne : g = 1
    · rw [ne]; exact one_mem _
    have d := R.sep u hu a ha (Ne.symm eq)
    have far : 10*D < gp a a u := by
      rw [gp,dist_self]; linarith [R.scale,R.delta]
    have h := R.turn _ hu _ t ne a a far
    rw [fix] at h
    linarith [R.delta]
  obtain ⟨t,_,st⟩ := stable_exists (Y := Y) g
  have low := orbit_bound R.hyp R.delta st u (by linarith [R.delta]) p
    (by linarith [R.scale,R.delta])
  have hi := stable_le st a
  rw [disp,fix,dist_self] at hi
  linarith [R.scale,R.delta]

namespace Wind
variable (W : R.Wind)

/-- Add every still missing apex near the hull of the old orbit.
The gap between 200D and 100D pays for thickening and bending. -/
def New (a : Y.X) : Prop :=
  a ∈ R.A ∧ ¬ R.N a ≤ W.H ∧ ∃ x ∈ W.O, ∃ y ∈ W.O, gp x y a < 200*D

def Seed (x : Y.X) : Prop := W.New x ∨ ∃ z ∈ W.O, dist x z ≤ 10*D

def gens : Set Y.G := {g | g ∈ W.H ∨ ∃ a, W.New a ∧ g ∈ R.N a}

def larger : Subgroup Y.G := closure W.gens

theorem subgroup : W.H ≤ W.larger := fun _ h => Subgroup.subset_closure (Or.inl h)

variable {W}

theorem New.sub (h : W.New a) : R.N a ≤ W.larger :=
  fun _ m => Subgroup.subset_closure (Or.inr ⟨a,h,m⟩)

theorem New.shift (h : W.New a) (hg : g ∈ W.H) : W.New (g • a) := by
  obtain ⟨ha,miss,u,hu,v,hv,near⟩ := h
  refine ⟨R.inv a ha g,fun le => miss ?_,_,W.stable g hg u hu,_,W.stable g hg v hv,
    by rw [gp_iso]; exact near⟩
  intro t ht
  have e := W.H.mul_mem (W.H.mul_mem (W.H.inv_mem hg) (le (R.conj a ha g t ht))) hg
  simpa [mul_assoc] using e

theorem Seed.shift (h : W.Seed x) (hg : g ∈ W.H) : W.Seed (g • x) := by
  rcases h with h|⟨v,hv,t⟩
  · exact Or.inl (h.shift hg)
  exact Or.inr ⟨_,W.stable g hg v hv,(Y.iso g _ _).trans_le t⟩

theorem Seed.attached (h : W.Seed x) (ha : a ∈ R.A) (ne : a ≠ x) :
    ∃ u ∈ W.O, 300*D ≤ gp x u a ∨ dist x u ≤ 10*D := by
  rcases h with ⟨hx,_,u,hu,v,hv,low⟩|⟨u,hu,d⟩
  · have d := R.sep _ ha _ hx ne
    have t := R.hyp u v a x
    rw [sub_le_iff_le_add,min_le_iff] at t
    rcases t with e|e
    · exact ⟨u,hu,Or.inl (by linarith [gp_side u x a,gp_comm x u a,dist_comm x a,R.scale,R.delta])⟩
    exact ⟨v,hv,Or.inl (by linarith [gp_side v x a,gp_comm x v a,dist_comm x a,R.scale,R.delta])⟩
  exact ⟨u,hu,Or.inr d⟩

theorem spread {t : ℝ} (ha : a ∈ R.A) (hx : W.Seed x) (hy : W.Seed y)
    (ne : a ≠ x) (nf : a ≠ y) (lim : t ≤ 200*D)
    (far : ∀ u ∈ W.O, ∀ v ∈ W.O, t ≤ gp u v a) :
    t-22*D ≤ gp x y a := by
  obtain ⟨u,hu,e⟩ := hx.attached ha ne
  obtain ⟨v,hv,f⟩ := hy.attached ha nf
  have first : t-11*D ≤ gp v x a := by
    rcases e with l|l
    · rw [gp_comm x u] at l
      linarith [gp_link R.hyp (far v hv u hu) (show t ≤ gp x u a by rw [gp_comm]; linarith [R.delta]),R.delta]
    linarith [far v hv u hu,Cone.gp_change v u x a,dist_comm u x,R.delta]
  rcases f with l|l
  · rw [gp_comm v x] at first
    exact (by linarith [R.delta] : t-22*D ≤ t-11*D-D).trans
      (gp_link R.hyp first (by linarith [R.delta] : t-11*D ≤ gp y v a))
  linarith [gp_comm x v a,Cone.gp_change x v y a,dist_comm v y,R.delta]

theorem bend (h : W.New a) (hg : g ∈ R.N a) (nz : g ≠ 1)
    (hx : W.Seed x) (hy : W.Seed y) : gp x (g • y) a ≤ 3*D := by
  by_cases e : a = x
  · subst x; simp [gp]; linarith [R.delta]
  by_cases f : a = y
  · subst y; rw [R.fix a h.1 g hg,gp_comm]; simp [gp]; linarith [R.delta]
  exact R.turn a h.1 g hg nz x y (by
    linarith [spread h.1 hx hy e f (by linarith [R.delta] : 100*D ≤ 200*D)
      (W.clear _ h.1 h.2.1),R.delta])

end Wind
end Rotors
end Engel.Stage
