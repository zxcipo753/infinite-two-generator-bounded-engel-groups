module

public import Engel.TransportedModels

@[expose] public section

/-! Normal closures for smaller rotation groups. Compactness of the
quotient by the smaller subgroup is not needed for this assertion. -/
namespace Engel.Stage.Rotors
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ}

theorem extend_at (origin : R.Origin) (cut : Cuts Y D) {a : Y.X} (ha : a ∈ R.A)
    (U : Subgroup Y.G) (sub : U ≤ R.N a)
    (norm : ∀ g : Y.G, g • a = a → ∀ h ∈ U, g*h*g⁻¹ ∈ U) :
    ∀ g ∈ normalClosure (U : Set Y.G), g • a = a → g ∈ U := by
  let B (x : Y.X) : Subgroup Y.G :=
    R.N x ⊓ ⨅ g : Y.G, ⨅ _ : g • x = a, U.comap (MulAut.conj g).toMonoidHom
  have mem (x : Y.X) (k : Y.G) :
      k ∈ B x ↔ k ∈ R.N x ∧ ∀ g : Y.G, g • x = a → g*k*g⁻¹ ∈ U := by
    simp only [B,mem_inf,mem_iInf,mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply]
  let T : Y.Rotors D ρ := { R with
    N := B
    conj := by
      intro x hx g k hk
      obtain ⟨m,t⟩ := (mem x k).mp hk
      refine (mem _ _).mpr ⟨R.conj x hx g k m,?_⟩
      intro y hy
      simpa only [mul_inv_rev,mul_assoc] using t (y*g) (by rw [mul_smul,hy])
    fix := fun x hx k hk => R.fix x hx k ((mem x k).mp hk).1
    turn := fun x hx k hk => R.turn x hx k ((mem x k).mp hk).1 }
  intro g hg fix
  have localized : ∀ k ∈ (U : Set Y.G), ∃ x ∈ T.A, k ∈ T.N x :=
    fun k m => ⟨a,ha,(mem a k).mpr ⟨sub m,fun t f => norm t f k m⟩⟩
  have good : T.Good g := exhaust (R := T) origin cut _ localized g hg
  simpa using ((mem a g).mp (good.fixed ha fix)).2 1 (one_smul _ _)

end Engel.Stage.Rotors

namespace Engel.Cone.Family
open Stage Subgroup
variable {Y : Stage} {L : ℝ} {P : Family Y L (10^35)}

theorem smaller_kernel (eqv : P.Equivariant) (hyp : Hyperbolic P.upstairs.X (10^5))
    (W : P.Index) (U : Subgroup Y.G) (sub : U ≤ P.N W)
    (norm : ∀ g ∈ P.E W, ∀ h ∈ U, g*h*g⁻¹ ∈ U) :
    ∀ g ∈ normalClosure (U : Set Y.G), g ∈ P.E W → g ∈ U := by
  let R := P.rotors eqv (by norm_num) (by norm_num) hyp
  have base : R.Origin := by
    change ∀ a ∈ Set.range P.tip, 100*(10:ℝ)^5 ≤ dist a P.upstairs.base
    rintro _ ⟨V,rfl⟩
    have h := height_bound P.radius (pieces_laws P.strong) (pieces_nonempty P.strong)
      (ρ := (10:ℝ)^35) (.apex V) (.base (P.φ Y.base)) V
    simp only [height,ite_true,sub_zero] at h
    exact (by norm_num : 100*(10:ℝ)^5 ≤ 10^35).trans h
  have le : U ≤ P.centered (P.tip W) := by rwa [P.centered_tip]
  exact Rotors.extend_at base (P.coarse_cuts (by norm_num)) (a := P.tip W) ⟨W,rfl⟩ U le norm

theorem extend_model {M : Type} [Group M] (eqv : P.Equivariant)
    (hyp : Hyperbolic P.upstairs.X (10^5)) (W : P.Index) (i : M →* Y.G)
    (inj : Function.Injective i) (im : i.range = P.E W)
    (V : Subgroup M) [n : V.Normal] (sub : V ≤ (P.N W).comap i) :
    ∃ N : Subgroup Y.G, N.Normal ∧ N.comap i = V := by
  let U := V.map i
  have le : U ≤ P.N W := map_le_iff_le_comap.mpr sub
  have norm : ∀ g ∈ P.E W, ∀ h ∈ U, g*h*g⁻¹ ∈ U := by
    rw [← im]
    rintro _ ⟨x,rfl⟩ _ ⟨y,m,rfl⟩
    exact ⟨_,n.conj_mem y m x,by rw [map_mul,map_mul,map_inv]⟩
  refine ⟨normalClosure (U : Set Y.G),inferInstance,le_antisymm ?_ ?_⟩
  · intro x hx
    have m := smaller_kernel eqv hyp W U le norm (i x) hx (by rw [← im]; exact ⟨x,rfl⟩)
    obtain ⟨y,hy,e⟩ := m
    exact inj e ▸ hy
  intro x hx
  exact subset_normalClosure (show i x ∈ (U : Set Y.G) from ⟨_,hx,rfl⟩)

end Engel.Cone.Family
