module

public import Engel.LocalRows

@[expose] public section

namespace Engel.Local
variable {𝕜 : Type} [Field 𝕜] {L : Type} [LieRing L] [LieAlgebra 𝕜 L]

variable {U : Type} [LieRing U] [LieAlgebra 𝕜 U]

theorem image_line (f : L →ₗ⁅𝕜⁆ U) (a : Bool → L) (n : ℕ) :
    line (f ∘ a) n = f '' line a n := by
  induction n with
  | zero => exact Set.range_comp _ _
  | succ n ih =>
    ext z
    rw [line,ih]
    constructor
    · rintro ⟨_,⟨y,h,rfl⟩,i,rfl⟩
      exact ⟨_,⟨y,h,i,rfl⟩,f.map_lie _ _⟩
    rintro ⟨_,⟨y,h,i,rfl⟩,rfl⟩
    exact ⟨_,⟨y,h,rfl⟩,i,f.map_lie _ _⟩

theorem image_generates (f : L →ₗ⁅𝕜⁆ U) (o : Function.Surjective f) {a : Bool → L}
    (h : Generates 𝕜 a) : Generates 𝕜 (f ∘ a) := by
  intro K he x
  obtain ⟨y,rfl⟩ := o x
  exact h (K.comap f) he y

theorem map_iterate (f : L →ₗ⁅𝕜⁆ U) (x y : L) (n : ℕ) :
    f ((fun v => ⁅x,v⁆)^[n] y) = (fun v => ⁅f x,v⁆)^[n] (f y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',LieHom.map_lie,ih]

def project (I : LieIdeal 𝕜 L) : L →ₗ⁅𝕜⁆ (L ⧸ I) :=
  { I.toSubmodule.mkQ with map_lie' := by intros; rfl }

theorem onto (I : LieIdeal 𝕜 L) : Function.Surjective (project I) :=
  I.toSubmodule.mkQ_surjective

theorem zero_iff (I : LieIdeal 𝕜 L) (v) : project I v = 0 ↔ v ∈ I :=
  Submodule.Quotient.mk_eq_zero _

structure Critical (𝕜 : Type) [Field 𝕜] (p : ℕ) [LieAlgebra 𝕜 L] (a : Bool → L) : Prop where
  gen : Generates 𝕜 a
  nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0
  alive : survives a (⊥ : LieIdeal 𝕜 L)
  large : ∀ I : LieIdeal 𝕜 L, (∃ x ∈ I, x ≠ (0 : L)) → ∃ n, line a n ⊆ I

theorem critical_image {p : ℕ} {a : Bool → L} (gen : Generates 𝕜 a)
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0)
    {I : LieIdeal 𝕜 L} (max : Maximal (survives a) I) :
    Critical 𝕜 p (project I ∘ a) := by
  refine ⟨image_generates _ (onto I) gen,?_,?_,?_⟩
  · intro x y
    obtain ⟨u,rfl⟩ := onto I x
    obtain ⟨v,rfl⟩ := onto I y
    rw [← map_iterate,nil,map_zero]
  · intro n h
    rw [image_line] at h
    exact max.1 n (fun x e => (zero_iff I _).mp ((LieSubmodule.mem_bot _).mp
      (h (Set.mem_image_of_mem _ e))))
  intro K nonzero
  obtain ⟨z,hz,ne⟩ := nonzero
  obtain ⟨x,rfl⟩ := onto I z
  let J := LieIdeal.comap (project I) K
  have le : I ≤ J := by
    intro t ht
    change project I t ∈ K
    rw [(zero_iff _ _).mpr ht]
    exact zero_mem _
  have hb : ¬ survives a J := fun m => ne ((zero_iff _ _).mpr (max.2 m le hz))
  unfold survives at hb
  obtain ⟨n,hn⟩ := not_forall.mp hb
  refine ⟨n,?_⟩
  rw [image_line]
  rintro _ ⟨w,hw,rfl⟩
  exact (not_not.mp hn) hw

end Engel.Local
