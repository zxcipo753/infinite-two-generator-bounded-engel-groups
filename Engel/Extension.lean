module

public import Engel.Retraction
public import Engel.FiniteCenters

@[expose] public section

namespace Engel
open Subgroup

namespace NC
open SemidirectProduct

variable {G H : Type} [Group G] [Group H] {f : H →* G}
    (s : Size) {K : Type} [Group K] [Finite K] (α : Cp s →* MulAut K)

/-- The old-subset alternative for a pair apex, from the two displayed
coordinates and the switch. The conjugator is shared by the whole set. -/
theorem pair_branch (Q : Subgroup G) (e : PairQ s α ≃* Q)
    (loc : ∀ T, Old f ((Q.subtype.comp e.toMonoidHom) '' T) ↔ Old (pairMap s α) T)
    (w : G) (fixed : ∀ x : K, w*(e (inl x)).val*w⁻¹ = (e (inl x)).val)
    (sw : w*(e (inr (gen s true))).val*w⁻¹ = (e (inr (gen s false))).val) :
    ∃ r : Q →* G, Old f (Set.range r) ∧ ∀ A : Set G, A ⊆ Q → Old f A →
      ∃ g : G, ∀ x : Q, x.val ∈ A → r x = g * x.val * g⁻¹ := by
  let j := Q.subtype.comp e.toMonoidHom
  let r := (j.comp (retract s α)).comp e.symm.toMonoidHom
  refine ⟨r,?_,?_⟩
  · obtain ⟨B,hB,sub⟩ := (loc _).mpr (retract_old s α)
    refine ⟨B,hB,?_⟩
    rintro _ ⟨x,rfl⟩
    exact sub ⟨_,⟨e.symm x,rfl⟩,rfl⟩
  intro A _ old
  have ho : Old (pairMap s α) (j ⁻¹' A) := by
    apply (loc _).mp
    obtain ⟨B,hB,sub⟩ := old
    exact ⟨B,hB,(Set.image_preimage_subset j A).trans sub⟩
  obtain ⟨g,hg⟩ := retract_conj s α j w fixed sw _ ho
  refine ⟨g,fun x hx => ?_⟩
  have eq : j (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
  exact (hg (e.symm x) (show j (e.symm x) ∈ A by rwa [eq])).trans (by rw [eq])

theorem axial_branch (Q : Subgroup G) (e : AxialQ s α ≃* Q)
    (loc : ∀ T, Old f ((Q.subtype.comp e.toMonoidHom) '' T) ↔ Old (axialMap s α) T) :
    ∃ L : Subgroup G, Old f L ∧ ∀ x ∈ Q, Old f {x} → x ∈ L := by
  let j := Q.subtype.comp e.toMonoidHom
  let L := (rightHom : AxialQ s α →* Cp s).ker
  refine ⟨L.map j,(loc _).mpr ((axial_designated s α _).mpr fun _ hy => hy),?_⟩
  intro x hx old
  let z : Q := ⟨x,hx⟩
  have eq : j (e.symm z) = x := congrArg Subtype.val (e.apply_symm_apply z)
  have ho : Old (axialMap s α) {e.symm z} := by
    apply (loc _).mp
    change Old f (j '' _)
    rwa [Set.image_singleton,eq]
  exact ⟨_,(axial_designated s α _).mp ho _ rfl,eq⟩

end NC

namespace Exterior.Apices
variable {Y Z : Stage} {s U D : ℝ} {f : Y.G →* Z.G} {C : Exterior Y Z f s U}
    (P : C.Apices) {c p : ℕ}

theorem step (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (invariant : ∀ g : Z.G, ∀ v ∈ P.nodes, g • v ∈ P.nodes)
    (centers : C.Centers) (hist : History c p Y.G)
    (groups : ∀ v : P.nodes, Engel.V c p (MulAction.stabilizer Z.G v.val))
    (ports : ∀ v : P.nodes, let Q := MulAction.stabilizer Z.G v.val
      (∃ K : Subgroup Z.G, Old f K ∧ ∀ x ∈ Q, Old f {x} → x ∈ K) ∨
      (∃ r : Q →* Z.G, Old f (Set.range r) ∧ ∀ A : Set Z.G, A ⊆ Q → Old f A →
        ∃ g : Z.G, ∀ x : Q, x.val ∈ A → r x = g * x.val * g⁻¹)) :
    Step c p f := by
  have sm := P.small_mark hs seg hyp (by linarith) centers
  refine ⟨C.epi,?_,C.embeds hs centers,fun F hF => C.marked centers sm F F hF hF,?_⟩
  · intro F fin
    by_cases old : Old f F
    · obtain ⟨L,hL,h⟩ := old
      exact variety_sub _ _ h (variety_image L f (history_variety hist _ hL))
    obtain ⟨v,hv,_⟩ := P.fixed_node hs seg hyp hd invariant F old
    exact variety_sub F (MulAction.stabilizer Z.G v.val) (fun x hx => hv x hx) (groups v)
  intro F fin new
  obtain ⟨v,hv,_⟩ := P.fixed_node hs seg hyp hd invariant F new
  let Q := MulAction.stabilizer Z.G v.val
  have : Finite Q := (groups v).1
  refine ⟨Q,this,fun x hx => hv x hx,?_,ports v⟩
  intro A sub g conj out
  have le : closure A ≤ Q := (closure_le _).mpr sub
  have : Finite (closure A) := Finite.of_injective _ (inclusion_injective le)
  have h : closure A ≤ Q.comap (MulAut.conj g).toMonoidHom :=
    (closure_le _).mpr fun x hx => conj x hx
  obtain ⟨B,hB,old⟩ := P.external_old hs seg hyp hd invariant v (closure A)
    (fun _ hx => le hx) g (fun _ hx => h hx) out
  exact ⟨B,hB,fun _ hx => old (subset_closure hx)⟩

end Exterior.Apices
end Engel
