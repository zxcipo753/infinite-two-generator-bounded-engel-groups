module

public import Engel.SideWind

@[expose] public section

namespace Engel.Stage.Rotors.Wind
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ} {W : R.Wind}
  {x y a b : Y.X} {g : Y.G} {n : ℕ}

theorem New.outward (ha : W.New a) {z : Y.X}
    (e : 10*D < gp x z a) (m : g ∈ R.N a) (ne : g ≠ 1) :
    dist x z ≤ dist x (g • z) := by
  have t := R.turn _ ha.1 _ m ne x z e
  have p := Y.iso g a z
  rw [R.fix _ ha.1 _ m] at p
  unfold gp at t e
  linarith [R.delta]

theorem New.toward (ha : W.New a) (hx : x ∈ W.O) (hb : W.New b)
    (diff : a ≠ b) (s : W.String n b y g) {v : Y.X} (hv : v ∈ W.O) :
    10*D < gp x (g • v) a := by
  have hd := R.delta
  have seed : W.Seed x := Or.inr ⟨_,hx,by rw [dist_self]; linarith⟩
  have f := spread ha.1 seed (Or.inl hb : W.Seed b)
    (by
      rintro rfl
      exact ha.2.1 (covers ha.1 hx)) diff
    (by linarith : 100*D ≤ 200*D) (W.clear a ha.1 ha.2.1)
  obtain ⟨z,l,i,_,r,t,_⟩ := s.trace (Or.inl ha)
    (Or.inr ⟨_,hv,by rw [dist_self]; linarith⟩)
  have q := t.backward (i := 0) (j := n+2) (by omega) le_rfl
  rw [l,i,r] at q
  have p : 50*D ≤ gp (g • v) b a := by
    rw [gp_comm a] at q
    linarith [gp_side (g • v) b a,dist_comm b a,R.sep _ ha.1 _ hb.1 diff,R.scale]
  linarith [gp_link R.hyp (by linarith : 50*D ≤ gp x b a) p]

/-- Removing the first new rotation never increases the distance.
This prevents an accumulation of errors between windmill stages. -/
theorem String.strip (s : W.String n a b g) (hx : x ∈ W.O) (hy : y ∈ W.O) :
    ∃ k ∈ W.H, dist x (k • y) ≤ dist x (g • y) := by
  induction s with
  | @last a r k ha m ne old =>
    refine ⟨k,old,?_⟩
    rw [mul_smul]
    exact ha.outward (by linarith [W.clear _ ha.1 ha.2.1 _ hx _ (W.stable _ old _ hy),R.delta]) m ne
  | @more n a b c r g ha m ne diff tail ih =>
    obtain ⟨k,hk,e⟩ := ih
    refine ⟨k,hk,e.trans ?_⟩
    rw [mul_smul]
    exact ha.outward (ha.toward hx tail.ends.1 diff tail hy) m ne

def layers (W : R.Wind) : ℕ → R.Wind
  | 0 => W
  | i+1 => (layers W i).advance

theorem inc (W : R.Wind) : Monotone (fun n => (W.layers n).H) :=
  monotone_nat_of_le_succ fun i => (W.layers i).subgroup

theorem remains (hx : x ∈ W.O) (i : ℕ) : x ∈ (W.layers i).O := by
  induction i with
  | zero => exact hx
  | succ i ih => exact grow ih (by rw [dist_self]; linarith [R.delta])

theorem strip_layers (hx : x ∈ W.O) (hy : y ∈ W.O) (m : g ∈ (W.layers n).H) :
    ∃ k ∈ W.H, dist x (k • y) ≤ dist x (g • y) := by
  induction n generalizing g with
  | zero => exact ⟨_,m,le_rfl⟩
  | succ n ih =>
    change g ∈ (W.layers n).larger at m
    obtain ⟨_,old|⟨_,_,_,_,s⟩⟩ := words m
    · exact ih old
    obtain ⟨k,hk,e⟩ := s.strip (remains hx n) (remains hy n)
    obtain ⟨u,hu,p⟩ := ih hk
    exact ⟨u,hu,p.trans e⟩

def CutsFrom (x : Y.X) (D : ℝ) : Prop :=
  ∀ y : Y.X, ∀ t, 0 ≤ t → t ≤ dist x y →
    ∃ z, dist x z ≤ t ∧ dist z y ≤ dist x y - t + D

theorem expands (hx : x ∈ W.O) (cut : CutsFrom x D) (i : ℕ)
    (y : Y.X) (near : dist x y ≤ i*D) : y ∈ (W.layers i).O := by
  induction i generalizing y with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at near
    obtain rfl := dist_eq_zero.mp (le_antisymm near dist_nonneg)
    exact hx
  | succ i ih =>
    rw [Nat.cast_succ] at near
    by_cases h : dist x y ≤ i*D
    · exact grow (ih y h) (by rw [dist_self]; linarith [R.delta])
    obtain ⟨z,l,r⟩ := cut y _ (mul_nonneg (Nat.cast_nonneg i) R.delta.le) (le_of_not_ge h)
    exact grow (ih z l) (by rw [dist_comm]; linarith [R.delta])

theorem all_layers (hx : x ∈ W.O) (cut : CutsFrom x D) {S : Set Y.G}
    (loc : ∀ k ∈ S, ∃ a ∈ R.A, k ∈ R.N a) (m : g ∈ normalClosure S) :
    ∃ n, g ∈ (W.layers n).H := by
  induction m using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨k,hk,e⟩ := Group.mem_conjugatesOfSet_iff.mp hg
    obtain ⟨v,rfl⟩ := isConj_iff.mp e
    obtain ⟨a,ha,t⟩ := loc k hk
    obtain ⟨i,hi⟩ := exists_nat_gt (dist x (v • a) / D)
    have p := expands hx cut i _ ((div_lt_iff₀ R.delta).mp hi).le
    exact ⟨i,covers (R.inv _ ha v) p (R.conj a ha v k t)⟩
  | one => exact ⟨0,one_mem _⟩
  | mul u v _ _ h k =>
    obtain ⟨n,p⟩ := h
    obtain ⟨m,q⟩ := k
    exact ⟨max n m,mul_mem (W.inc (le_max_left n m) p) (W.inc (le_max_right n m) q)⟩
  | inv u _ h =>
    obtain ⟨n,p⟩ := h
    exact ⟨n,inv_mem p⟩

end Engel.Stage.Rotors.Wind
