module

public import Engel.History

@[expose] public section

/-! Simultaneous descent for tables of partial conjugations.
An index distinguishes positions even when their marks are equal. -/
namespace Engel
open Subgroup
variable {I L G H M : Type} [Group G] [Group H] [Group M] {c p : ℕ}

def src (t : I → I → Prop) : Set I := {i | ∃ j, t i j}
def dst (t : I → I → Prop) : Set I := {j | ∃ i, t i j}

def Linked (t : I → I → Prop) (D S : Set I) : Prop := ∀ i ∈ D, ∃ j ∈ S, t i j

/-- Given any external letter, each protected class lies on one side of
its table, possibly after applying a common letter. -/
structure Cover (T : L → I → I → Prop) (C : Set (Set I)) : Prop where
  covers : ∀ i, ∃ D ∈ C, i ∈ D
  sides : ∀ l, ∀ D ∈ C, ∃ S, (S = src (T l) ∨ S = dst (T l)) ∧
    (D ⊆ S ∨ ∃ a, Linked (T a) D S)

variable {T : L → I → I → Prop} {C : Set (Set I)} {x : I → M}

def Acts (T : L → I → I → Prop) (x : I → M) (φ : M →* G) : Prop :=
  ∀ l, ∃ g : G, ∀ i j, T l i j → g * φ (x i) * g⁻¹ = φ (x j)

def FaithfulOn (C : Set (Set I)) (x : I → M) (φ : M →* G) : Prop :=
  ∀ D ∈ C, Set.InjOn φ (closure (x '' D) : Set M)

def Realization (c p : ℕ) (T : L → I → I → Prop) (C : Set (Set I)) (x : I → M) : Prop :=
  ∃ (P : Type) (_ : Group P) (φ : M →* P), V c p P ∧ Acts T x φ ∧ FaithfulOn C x φ

theorem lift_tables {f : H →* G} (st : Step c p f) {φ : M →* G}
    (ha : Acts T x φ) (hi : FaithfulOn C x φ) (ho : Old f (Set.range φ)) :
    ∃ ψ : M →* H, Acts T x ψ ∧ FaithfulOn C x ψ := by
  obtain ⟨F,hF,h⟩ := ho
  have hinj : Function.Injective (f.subgroupMap F) := fun a b he =>
    Subtype.ext (st.embeds F hF a.property b.property (congrArg Subtype.val he))
  let e := MulEquiv.ofBijective (f.subgroupMap F) ⟨hinj, f.subgroupMap_surjective F⟩
  let θ := φ.codRestrict (F.map f) (fun a => h ⟨a,rfl⟩)
  let ψ := F.subtype.comp (e.symm.toMonoidHom.comp θ)
  have he (m : M) : f (ψ m) = φ m := congrArg Subtype.val (e.apply_symm_apply (θ m))
  refine ⟨ψ,?_,?_⟩
  · intro l
    obtain ⟨g,hg⟩ := ha l
    obtain ⟨u,hu⟩ := st.marked F hF g
    exact ⟨u,fun i j ht => hu _ (e.symm (θ (x i))).property _ (e.symm (θ (x j))).property
      (by change g * f (ψ (x i)) * g⁻¹ = f (ψ (x j)); rw [he,he,hg i j ht])⟩
  · intro D hD a h₁ b h₂ hab
    apply hi D hD h₁ h₂
    rw [← he, ← he, hab]

theorem tables [Finite M] (hist : History c p G) (cov : Cover T C)
    (gen : closure (Set.range x) = ⊤) (φ : M →* G)
    (ha : Acts T x φ) (hi : FaithfulOn C x φ) : Realization c p T C x := by
  induction hist with
  | start tf =>
    have hf : Finite φ.range := (Set.finite_range φ).to_subtype
    have : Subsingleton φ.range := ⟨fun x y =>
      Subtype.ext ((free_finite_trivial tf _ x).trans (free_finite_trivial tf _ y).symm)⟩
    refine ⟨φ.range,inferInstance,φ.rangeRestrict,
      ⟨hf,Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩,
      fun _ => ⟨1,fun _ _ _ => Subsingleton.elim _ _⟩,?_⟩
    exact fun D hD _ hu _ hv he => hi D hD hu hv (congrArg Subtype.val he)
  | @next H G _ _ f _ st ih =>
    have descend (ψ : M →* G) (a : Acts T x ψ) (i : FaithfulOn C x ψ)
        (o : Old f (Set.range ψ)) : Realization c p T C x := by
      obtain ⟨θ,hθ,hiθ⟩ := lift_tables st a i o
      exact ih θ hθ hiθ
    by_cases ho : Old f (Set.range φ)
    · exact descend φ ha hi ho
    obtain ⟨Q,hQ,hsub,hu,kind⟩ :=
      st.apex φ.range (Set.finite_range φ).to_subtype ho
    let θ := φ.codRestrict Q (fun m => hsub ⟨m,rfl⟩)
    by_cases hin : Acts T x θ
    · refine ⟨Q,inferInstance,θ,st.finite_groups Q hQ,hin,?_⟩
      exact fun D hD _ h₁ _ h₂ he => hi D hD h₁ h₂ (congrArg Subtype.val he)
    let marks := fun D : Set I => (φ ∘ x) '' D
    have hmarks (D : Set I) : marks D ⊆ Q := by
      rintro _ ⟨i,_,rfl⟩
      exact (θ (x i)).property
    have ext (l : L) (g : G) (hg : ∀ i j, T l i j → g * φ (x i) * g⁻¹ = φ (x j))
        (hn : g ∉ Q) : Old f (marks (src (T l))) ∧ Old f (marks (dst (T l))) := by
      constructor
      · apply hu _ (hmarks _) g _ hn
        rintro _ ⟨i,⟨j,hij⟩,rfl⟩
        change g * φ (x i) * g⁻¹ ∈ Q
        rw [hg i j hij]
        exact (θ (x j)).property
      · apply hu _ (hmarks _) g⁻¹ _ (mt Q.inv_mem_iff.mp hn)
        rintro _ ⟨j,⟨i,hij⟩,rfl⟩
        change g⁻¹ * φ (x j) * (g⁻¹)⁻¹ ∈ Q
        rw [← hg i j hij, inv_inv, mul_assoc g, inv_mul_cancel_left, inv_mul_cancel_right]
        exact (θ (x i)).property
    have move (l : L) (g : G) (hg : ∀ i j, T l i j → g * φ (x i) * g⁻¹ = φ (x j))
        (h : g ∈ Q) : ∀ i j, T l i j → (⟨g,h⟩ : Q)*θ (x i)*(⟨g,h⟩ : Q)⁻¹ = θ (x j) :=
      fun i j ht => Subtype.ext (hg i j ht)
    have blocks (D : Set I) (hD : D ∈ C) : Old f (marks D) := by
      by_contra bad
      apply hin
      intro l
      obtain ⟨g,hg⟩ := ha l
      by_cases hgQ : g ∈ Q
      · exact ⟨_, move l g hg hgQ⟩
      obtain ⟨hs,ht⟩ := ext l g hg hgQ
      obtain ⟨S,hS,hlink⟩ := cov.sides l D hD
      have os : Old f (marks S) := hS.elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ ht)
      exfalso
      apply bad
      rcases hlink with h | ⟨a,h⟩
      · obtain ⟨F,hF,h'⟩ := os
        exact ⟨F,hF,(Set.image_mono h).trans h'⟩
      obtain ⟨u,hu'⟩ := ha a
      apply old_conj st.onto os u
      rintro _ ⟨i,hi',rfl⟩
      obtain ⟨j,hj,hij⟩ := h i hi'
      exact ⟨j,hj,(hu' i j hij).symm⟩
    rcases kind with ⟨K,hK,h⟩ | ⟨r,hr,port⟩
    · exfalso
      apply ho
      obtain ⟨F,hF,hsub'⟩ := hK
      have le : closure (Set.range x) ≤ K.comap φ := by
        rw [closure_le]
        rintro _ ⟨i,rfl⟩
        obtain ⟨D,hD,hi'⟩ := cov.covers i
        obtain ⟨A,hA,hb⟩ := blocks D hD
        exact h _ (θ (x i)).property ⟨A,hA,Set.singleton_subset_iff.mpr (hb ⟨i,hi',rfl⟩)⟩
      rw [gen] at le
      exact ⟨F,hF,by rintro _ ⟨m,rfl⟩; exact hsub' (le (mem_top m))⟩
    let ψ := r.comp θ
    have agree (D : Set I) (hd : Old f (marks D)) :
        ∃ u : G, ∀ i ∈ D, ψ (x i) = u * φ (x i) * u⁻¹ := by
      obtain ⟨u,h⟩ := port _ (hmarks D) hd
      exact ⟨u, fun i hD => h (θ (x i)) ⟨i,hD,rfl⟩⟩
    apply descend ψ
    · intro l
      obtain ⟨g,hg⟩ := ha l
      by_cases hgQ : g ∈ Q
      · refine ⟨r ⟨g,hgQ⟩, fun i j ht => ?_⟩
        simpa only [ψ, MonoidHom.comp_apply, map_mul, map_inv] using congrArg r (move l g hg hgQ i j ht)
      obtain ⟨hs,ht⟩ := ext l g hg hgQ
      obtain ⟨u,hu'⟩ := agree _ hs
      obtain ⟨v,hv⟩ := agree _ ht
      refine ⟨v*g*u⁻¹,fun i j he => ?_⟩
      rw [hu' i ⟨j,he⟩,hv j ⟨i,he⟩,← hg i j he]
      group
    · intro D hD
      obtain ⟨u,hu'⟩ := agree D (blocks D hD)
      let t := (MulAut.conj u).toMonoidHom.comp φ
      have eq : Set.EqOn t ψ (x '' D) := by
        rintro _ ⟨i,hi',rfl⟩
        exact (hu' i hi').symm
      have inj : Set.InjOn t (closure (x '' D) : Set M) :=
        fun _ h₁ _ h₂ e => hi D hD h₁ h₂ ((MulAut.conj u).injective e)
      exact inj.congr (MonoidHom.eqOn_closure eq)
    · obtain ⟨F,hF,hle⟩ := hr
      exact ⟨F,hF,by rintro _ ⟨m,rfl⟩; exact hle ⟨θ m,rfl⟩⟩

end Engel
