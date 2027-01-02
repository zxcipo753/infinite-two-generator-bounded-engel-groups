module

public import Engel.CarrierOrbits

@[expose] public section

namespace Engel.Cone.Family
open Subgroup
variable {Y : Stage} {L ρ : ℝ} {P : Family Y L ρ} {r : NC.Size}

/-- The kernel on a representative is normal in the full stabilizer
because its pullback is the kernel of an actual model map. -/
theorem kernel_normal {A B : Type} [Group A] [Group B] {G : Type} [Group G]
    (N E : Subgroup G) (sub : N ≤ E) (i : A →* G) (q : A →* B)
    (im : i.range = E) (eq : N.comap i = q.ker)
    (a : G) (ha : a ∈ E) (b : G) (hb : b ∈ N) : a*b*a⁻¹ ∈ N := by
  have m := sub hb
  rw [← im] at ha m
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := m
  rw [← map_inv,← map_mul,← map_mul,← mem_comap,eq]
  have e : y ∈ q.ker := eq ▸ (show y ∈ N.comap i from hb)
  rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp e,mul_one,mul_inv_cancel]

theorem Presentation.normal {W : P.Index} (h : P.Presentation W r)
    (a : Y.G) (ha : a ∈ P.E W) (b : Y.G) (hb : b ∈ P.N W) : a*b*a⁻¹ ∈ P.N W := by
  obtain ⟨K,_,α,_,_,_,⟨i,_,im,e⟩|⟨i,_,_,im,e,_⟩⟩ := h
  · exact kernel_normal _ _ (P.kernel_le W) i _ im e a ha b hb
  exact kernel_normal _ _ (P.kernel_le W) i _ im e a ha b hb

def Transport (P : Family Y L ρ) (N : P.Index → Subgroup Y.G) : Prop :=
  ∀ V, ∃ W g, P.shiftPiece g W = V ∧ N V = (P.N W).map (MulAut.conj g).toMonoidHom

/-- Use one model on each orbit. Normality absorbs the ambiguity of
the element identifying a piece with its representative. -/
theorem choose_kernels (model : ∀ W, P.Presentation W r) :
    ∃ N, P.Transport N ∧ ∀ V g, ∀ h ∈ N V, g*h*g⁻¹ ∈ N (P.shiftPiece g V) := by
  obtain ⟨B,t,act,inv⟩ := P.representatives
  let N (V) := (P.N (B V)).map (MulAut.conj (t V)).toMonoidHom
  refine ⟨N,fun V => ⟨_,_,act V,rfl⟩,?_⟩
  rintro V g _ ⟨a,m,rfl⟩
  let u := t (P.shiftPiece g V)
  let s := u⁻¹ * (g * t V)
  have fix : s ∈ P.E (B V) := by
    rw [← P.fixed_carrier]
    have e : P.shiftPiece u (B V) = P.shiftPiece g V := by
      have p := act (P.shiftPiece g V)
      rw [inv] at p
      exact p
    have mul (j k W) : P.shiftPiece (j*k) W = P.shiftPiece j (P.shiftPiece k W) :=
      translate_mul _ _ _ _ _
    unfold s
    rw [mul,mul,act,← e,P.shift_cancel]
  have h := (model (B V)).normal s fix a m
  unfold N
  rw [inv]
  refine ⟨_,h,?_⟩
  change u*(s*a*s⁻¹)*u⁻¹ = g*(t V*a*(t V)⁻¹)*g⁻¹
  unfold s
  group

variable {N : P.Index → Subgroup Y.G}

theorem Transport.sub (h : P.Transport N) (V : P.Index) : N V ≤ P.E V := by
  obtain ⟨W,g,rfl,e⟩ := h V
  rw [e]
  rintro _ ⟨k,m,rfl⟩
  exact (P.move_stabilizer W g k).mpr (P.kernel_le W m)

/-- Replace only the local subgroups. The upstairs metric, action,
piece index and rescaling remain definitionally unchanged. -/
noncomputable def reassign (h : P.Transport N) : Family Y L ρ :=
  { P with
    N := N
    fix := fun V k m => (P.mem_E V k).mp (h.sub V m)
    move := by
      intro V
      obtain ⟨W,g,rfl,e⟩ := h V
      rw [e]
      exact P.move_floor g W
    compact := by
      intro V
      obtain ⟨W,g,rfl,e⟩ := h V
      rw [e]
      exact P.move_domain g W }

end Engel.Cone.Family
