module

public import Engel.WindExhaustion

@[expose] public section

namespace Engel.Stage.Rotors
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ}
  {J : Subgroup Y.G} {x y o a b : Y.X} {g : Y.G}

/-- Choose one end of the fixed side first, then almost minimize
the sum of the two remaining side lengths over the moving orbit. -/
structure Balanced (R : Y.Rotors D ρ) (J : Subgroup Y.G) (x o y : Y.X) : Prop where
  sub : ∀ a ∈ R.A, R.N a ≤ J
  base : ∀ g ∈ J, dist x o ≤ dist x (g • o) + D
  cost : ∀ g ∈ J, dist x y + dist o y ≤ dist x (g • y) + dist o (g • y) + D

theorem Balanced.swap (h : R.Balanced J x o y) : R.Balanced J o x y := by
  refine ⟨h.sub,?_,?_⟩
  · intro g hg
    have e := h.base g⁻¹ (J.inv_mem hg)
    rw [← Y.iso g x (g⁻¹ • o),smul_inv_smul,dist_comm (g • x),dist_comm x o] at e
    exact e
  intro g hg
  linarith [h.cost g hg]

/-- A nonidentity turn cannot align the moving endpoint with a fixed
one. Otherwise it improves the fixed side or decreases the sum. -/
theorem Balanced.turn (h : R.Balanced J x o y) (ha : a ∈ R.A) (m : g ∈ R.N a)
    (ne : g ≠ 1) : gp x (g • y) a ≤ 10*D := by
  have hd := R.delta
  by_contra! t
  have e := R.turn _ ha _ ((R.N a).inv_mem m) (inv_ne_one.mpr ne) _ _ t
  rw [inv_smul_smul] at e
  have fix := R.fix _ ha _ m
  have eq (v : Y.X) : dist a (g • v) = dist a v := by
    have z := Y.iso g a v
    rwa [fix] at z
  have u : gp o y a ≤ 6*D := by
    by_contra! high
    have e' := gp_turn R.hyp (gp_comm y x a |>.trans_le e)
      (by rw [gp_comm]; linarith : 3*D+D < gp y o a)
    have w := gp_iso g o y a
    rw [fix] at w
    have low := gp_link R.hyp (show 6*D ≤ gp x (g • y) a by linarith)
      (show 6*D ≤ gp (g • o) (g • y) a by linarith)
    unfold gp at e' low
    linarith [eq o,h.base g (h.sub a ha m)]
  have pos := gp_nonneg o (g • y) a
  unfold gp at pos u t e
  linarith [eq y,h.cost g (h.sub a ha m)]

def EndOf (x y u : Y.X) : Prop := u = x ∨ u = y

def Near (R : Y.Rotors D ρ) (x y a : Y.X) : Prop :=
  a ∈ R.A ∧ gp x y a < 150*D

def Mark (R : Y.Rotors D ρ) (x y u : Y.X) : Prop :=
  EndOf x y u ∨ R.Near x y u

variable {u v : Y.X}

theorem Mark.product (h : R.Mark x y u) : gp x y u ≤ 150*D := by
  rcases h with (rfl|rfl)|h
  · rw [gp,dist_self]; linarith [R.delta]
  · rw [gp,dist_self]; linarith [R.delta,dist_comm x u]
  exact h.2.le

theorem Mark.direction (h : R.Mark x y u) (ha : a ∈ R.A) (ne : a ≠ u) :
    ∃ s, EndOf x y s ∧ (s = u ∨ 300*D ≤ gp s u a) := by
  rcases h with h|h
  · exact ⟨u,h,Or.inl rfl⟩
  have gap := R.sep _ ha _ h.1 ne
  have low := R.hyp x y a u
  rw [sub_le_iff_le_add,min_le_iff] at low
  rcases low with l|l
  · exact ⟨x,Or.inl rfl,Or.inr (by linarith [h.2,R.scale,R.delta,gp_side x u a,dist_comm a u])⟩
  exact ⟨y,Or.inr rfl,Or.inr (by linarith [h.2,R.scale,R.delta,gp_side y u a,dist_comm a u])⟩

theorem Balanced.ends (h : R.Balanced J x o y) (ha : a ∈ R.A) (m : g ∈ R.N a)
    (ne : g ≠ 1) (hu : EndOf x y u) (hv : EndOf x y v) :
    gp u (g • v) a ≤ 10*D := by
  have same (p : Y.X) : gp p (g • p) a ≤ 10*D := by
    by_cases t : 10*D < gp p p a
    · linarith [R.turn a ha g m ne _ _ t,R.delta]
    rw [gp,dist_self] at t
    linarith [gp_upper p (g • p) a]
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact same _
  · exact h.turn ha m ne
  · have e := h.turn ha ((R.N a).inv_mem m) (inv_ne_one.mpr ne)
    rw [← gp_iso g,smul_inv_smul,R.fix _ ha _ m,gp_comm] at e
    exact e
  exact same _

theorem Balanced.bend (h : R.Balanced J x o y) (ha : a ∈ R.A) (m : g ∈ R.N a)
    (ne : g ≠ 1) (hu : R.Mark x y u) (hv : R.Mark x y v) :
    gp u (g • v) a ≤ 12*D := by
  have hd := R.delta
  by_cases eq : a = u
  · subst u; simp [gp]; linarith
  by_cases ef : a = v
  · subst v; rw [R.fix _ ha _ m,gp_comm]; simp [gp]; linarith
  obtain ⟨s,hs,es⟩ := hu.direction ha eq
  obtain ⟨t,ht,et⟩ := hv.direction ha ef
  have e := h.ends ha m ne hs ht
  have e' : gp (g • t) u a ≤ 11*D := by
    rcases es with rfl|l
    · rw [gp_comm]; linarith
    linarith [gp_turn R.hyp e (by linarith : 10*D+D < gp s u a)]
  rcases et with rfl|l
  · rw [gp_comm]; linarith
  rw [← gp_iso g,R.fix _ ha _ m] at l
  linarith [gp_turn R.hyp e' (by linarith : 11*D+D < gp (g • t) (g • v) a)]

end Engel.Stage.Rotors
