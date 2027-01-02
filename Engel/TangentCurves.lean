module

public import Engel.LieDegree

@[expose] public section

namespace Engel.Quadratic
variable {𝕜 L : Type} [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
  {f g : 𝕜 → L} {m n : ℕ}

theorem Degree.enlarge (h : Degree m f) (le : m ≤ n) : Degree n f := by
  induction n,le using Nat.le_induction with
  | base => exact h
  | succ _ _ k => exact k.raise

/-- A polynomial curve through x with tangent [b,x]. -/
def Jet (b x : L) (f : 𝕜 → L) : Prop :=
  ∃ n d, Degree n d ∧ d 0 = ⁅b,x⁆ ∧ ∀ t, f t = x + t • d t

variable {b x y : L}

theorem Jet.lie (a : Jet b x f) (c : Jet b y g) : Jet b ⁅x,y⁆ (fun t => ⁅f t,g t⁆) := by
  obtain ⟨m,F,u,v,e⟩ := a
  obtain ⟨n,G,r,s,k⟩ := c
  have dg : Degree (n+1) g := by rw [funext k]; exact (Degree.const _ _).add r.times
  have z : g 0 = y := by simp [k]
  have q := ((Degree.const (K := 𝕜) 0 x).lie r).enlarge
    (by omega : 0+n ≤ m+(n+1))
  refine ⟨_,_,(u.lie dg).add q,?_,?_⟩
  · rw [v,z,s,leibniz_lie b x y]
  intro t
  dsimp only
  rw [e t,add_lie,smul_lie,k t,lie_add,lie_smul,smul_add]
  abel

theorem Jet.iterate (a : Jet b x f) (c : Jet b y g) (n : ℕ) :
    Jet b ((fun v => ⁅x,v⁆)^[n] y) (fun t => (fun v => ⁅f t,v⁆)^[n] (g t)) := by
  induction n with
  | zero => exact c
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact a.lie ih

def Flexible (𝕜 : Type) [Field 𝕜] [LieAlgebra 𝕜 L] (S : Set L) :=
  ∀ x ∈ S, ∀ b : L, ∃ f : 𝕜 → L, Jet b x f ∧ ∀ t, f t ∈ S

theorem flexible_univ (𝕜 : Type) [Field 𝕜] [LieAlgebra 𝕜 L] :
    Flexible 𝕜 (Set.univ : Set L) :=
  fun x _ b => ⟨fun t => x + t • ⁅b,x⁆,⟨0,_,Degree.const _ _,rfl,fun _ => rfl⟩,
    fun _ => Set.mem_univ _⟩

theorem Flexible.transform {S : Set L} (h : Flexible 𝕜 S) (op : L → L → L)
    (rule : ∀ {b x y : L} {f g : 𝕜 → L}, Jet b x f → Jet b y g →
      Jet b (op x y) (fun t => op (f t) (g t))) :
    Flexible 𝕜 {z | ∃ x ∈ S, ∃ y : L, z = op x y} := by
  rintro _ ⟨x,m,y,rfl⟩ b
  obtain ⟨f,u,v⟩ := h _ m b
  obtain ⟨g,j,_⟩ := flexible_univ 𝕜 y (Set.mem_univ y) b
  exact ⟨_,rule u j,fun t => ⟨_,v t,g t,rfl⟩⟩

theorem Jet.in_span [Infinite 𝕜] {S : Set L}
    (a : Jet b x f) (hx : x ∈ S) (h : ∀ t, f t ∈ S) : ⁅b,x⁆ ∈ Submodule.span 𝕜 S := by
  classical
  let V := Submodule.span 𝕜 S
  obtain ⟨n,d,j,q,e⟩ := a
  obtain ⟨F,m,l⟩ := (Set.infinite_univ (α := 𝕜)).sdiff (Set.finite_singleton 0)
    |>.exists_subset_card_eq (n+1)
  rw [← q]
  apply (Submodule.Quotient.mk_eq_zero V).mp
  apply (j.transfer V.mkQ).vanish F (by omega)
  intro t ht
  apply (Submodule.Quotient.mk_eq_zero V).mpr
  have ne : t ≠ 0 := (m ht).2
  have k : f t - x ∈ V := sub_mem (Submodule.subset_span (h t)) (Submodule.subset_span hx)
  rw [e,add_sub_cancel_left] at k
  simpa only [smul_smul,inv_mul_cancel₀ ne,one_smul] using V.smul_mem t⁻¹ k

end Engel.Quadratic
