module

public import Engel.Windmill

@[expose] public section

namespace Engel.Stage.Rotors.Wind
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ} (W : R.Wind)

/-- A nonempty string of n+1 newly adjoined rotations followed by
one element of the previous group. The last label is pulled back
through that final element. -/
inductive String : ℕ → Y.X → Y.X → Y.G → Prop
  | last {a : Y.X} {r h : Y.G} (ha : W.New a) (hr : r ∈ R.N a)
    (ne : r ≠ 1) (old : h ∈ W.H) : String 0 a (h⁻¹ • a) (r*h)
  | more {n : ℕ} {a b c : Y.X} {r g : Y.G} (ha : W.New a) (hr : r ∈ R.N a)
    (ne : r ≠ 1) (diff : a ≠ c) (tail : String n c b g) : String (n+1) a b (r*g)

def AtMost (n : ℕ) (g : Y.G) : Prop :=
  g ∈ W.H ∨ ∃ k < n, ∃ a b, W.String k a b g

variable {W} {n : ℕ} {a b c : Y.X} {r h g : Y.G}

theorem String.ends (s : W.String n a b g) : W.New a ∧ W.New b := by
  induction s with
  | last ha _ _ old => exact ⟨ha,ha.shift (W.H.inv_mem old)⟩
  | more ha _ _ _ _ ih => exact ⟨ha,ih.2⟩

theorem String.member (s : W.String n a b g) : g ∈ W.larger := by
  induction s with
  | last ha hr _ old => exact W.larger.mul_mem (ha.sub hr) (W.subgroup old)
  | more ha hr _ _ _ ih => exact W.larger.mul_mem (ha.sub hr) ih

theorem String.old_left (s : W.String n a b g) (hh : h ∈ W.H) :
    W.String n (h • a) b (h*g) := by
  induction s with
  | @last a r v ha hr ne old =>
    have nz : h*r*h⁻¹ ≠ 1 := fun e => ne (by
      simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,mul_one] using
        congrArg (fun z => h⁻¹*(z*h)) e)
    have t := String.last (ha.shift hh) (R.conj _ ha.1 _ _ hr) nz (W.H.mul_mem hh old)
    rw [mul_inv_rev,mul_smul,inv_smul_smul,show h*r*h⁻¹*(h*v) = h*(r*v) by group] at t
    exact t
  | @more n a b c r v ha hr ne diff tail ih =>
    have nz : h*r*h⁻¹ ≠ 1 := fun e => ne (by
      simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,one_mul,mul_one] using
        congrArg (fun z => h⁻¹*(z*h)) e)
    rw [show h*(r*v) = h*r*h⁻¹*(h*v) by group]
    exact .more (ha.shift hh) (R.conj _ ha.1 _ _ hr) nz
      (fun e => diff (MulAction.injective h e)) ih

theorem String.add_left (s : W.String n a b g) (hc : W.New c) (hr : r ∈ R.N c) :
    W.AtMost (n+2) (r*g) := by
  by_cases ne : r = 1
  · rw [ne,one_mul]; exact Or.inr ⟨n,by omega,_,_,s⟩
  by_cases eq : c = a
  · subst c
    cases s with
    | @last a u v ha hu _ old =>
      rw [← mul_assoc]
      by_cases e : r*u = 1
      · rw [e,one_mul]; exact Or.inl old
      exact Or.inr ⟨0,by omega,_,_,.last ha ((R.N a).mul_mem hr hu) e old⟩
    | @more n a b d u v ha hu _ diff tail =>
      rw [← mul_assoc]
      by_cases e : r*u = 1
      · rw [e,one_mul]; exact Or.inr ⟨n,by omega,_,_,tail⟩
      exact Or.inr ⟨n+1,by omega,_,_,.more ha ((R.N a).mul_mem hr hu) e diff tail⟩
  exact Or.inr ⟨n+1,by omega,_,_,.more hc hr ne eq s⟩

theorem AtMost.add_left (s : W.AtMost n g) (hr : r ∈ W.gens) :
    W.AtMost (n+1) (r*g) := by
  rcases hr with old|⟨c,hc,h⟩
  · rcases s with m|⟨k,l,a,b,t⟩
    · exact Or.inl (W.H.mul_mem old m)
    exact Or.inr ⟨k,by omega,_,_,t.old_left old⟩
  rcases s with m|⟨k,l,a,b,t⟩
  · by_cases ne : r = 1
    · rw [ne,one_mul]; exact Or.inl m
    exact Or.inr ⟨0,by omega,_,_,.last hc h ne m⟩
  rcases t.add_left hc h with m|⟨j,e,d,f,p⟩
  · exact Or.inl m
  exact Or.inr ⟨j,by omega,_,_,p⟩

theorem words (m : g ∈ W.larger) : ∃ n, W.AtMost n g := by
  induction m using Subgroup.closure_induction_left with
  | one => exact ⟨0,Or.inl W.H.one_mem⟩
  | mul_left x hx y _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨_,t.add_left hx⟩
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨n,t⟩ := ih
    refine ⟨_,t.add_left ?_⟩
    rcases hx with h|⟨c,hc,he⟩
    · exact Or.inl (W.H.inv_mem h)
    exact Or.inr ⟨c,hc,(R.N c).inv_mem he⟩

/-- A rotation on the pulled-back last label merges with the final
syllable, with possible cancellation. -/
theorem String.merge (s : W.String n a b g) (hr : r ∈ R.N b) :
    W.AtMost (n+1) (g*r) := by
  induction s with
  | @last a u h ha hu _ old =>
    have c := R.conj _ (ha.shift (W.H.inv_mem old)).1 h _ hr
    rw [smul_inv_smul] at c
    rw [show u*h*r = (u*(h*r*h⁻¹))*h by group]
    by_cases e : u*(h*r*h⁻¹) = 1
    · rw [e,one_mul]; exact Or.inl old
    exact Or.inr ⟨0,by omega,_,_,.last ha ((R.N a).mul_mem hu c) e old⟩
  | more ha hu _ _ _ ih =>
    rw [mul_assoc]
    exact (ih hr).add_left (Or.inr ⟨_,ha,hu⟩)

end Engel.Stage.Rotors.Wind
