module

public import Engel.LocalRotations
public import Engel.Extension
public import Engel.Saturation

@[expose] public section

namespace Engel
open Subgroup NC SemidirectProduct

variable {H G X : Type} [Group H] [Group G] [MulAction G X] {c p : ℕ}

/-- For a subgroup, containment in an old image and equality with
a conjugated image give the same test. Restrict the old lift first. -/
theorem old_subgroup {f : H →* G} (onto : Function.Surjective f) (F : Subgroup G) :
    Old f F ↔ ∃ K : Subgroup H, Finite K ∧ ∃ g : G,
      (K.map f).map (MulAut.conj g).toMonoidHom = F := by
  constructor
  · rintro ⟨K,hK,sub⟩
    let L := K ⊓ F.comap f
    have fin : Finite L := Finite.of_injective _ (inclusion_injective
      (show L ≤ K from inf_le_left))
    refine ⟨L,fin,1,?_⟩
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      simpa using (show f a ∈ F from ha.2)
    intro hx
    obtain ⟨a,ha,eq⟩ := sub hx
    exact ⟨_,⟨a,⟨ha,show f a ∈ F by rwa [eq]⟩,rfl⟩,by simp [eq]⟩
  rintro ⟨K,hK,g,rfl⟩
  apply old_conj onto (S := K.map f) ⟨K,hK,Set.Subset.rfl⟩ g⁻¹
  rintro _ ⟨x,hx,rfl⟩
  change g⁻¹ * (g*x*g⁻¹) * (g⁻¹)⁻¹ ∈ K.map f
  rw [inv_inv,mul_assoc g,inv_mul_cancel_left,inv_mul_cancel_right]
  exact hx

theorem first_history (start : ∀ g : G, IsOfFinOrder g → g = 1) : History c p G :=
  History.start start

/-- Pass from marked conjugations of finite subgroups to a table
containing all entries on which a given conjugator takes values in F. -/
theorem restrict_marked (f : H →* G)
    (marking : ∀ K L : Subgroup H, Finite K → Finite L → ∀ g : G,
      (∀ x ∈ K, g*f x*g⁻¹ ∈ L.map f) →
      ∃ h : H, ∀ x ∈ K, ∀ y ∈ L, g*f x*g⁻¹ = f y → h*x*h⁻¹ = y)
    (F : Subgroup H) (fin : Finite F) (g : G) :
    ∃ h : H, ∀ x ∈ F, ∀ y ∈ F, g*f x*g⁻¹ = f y → h*x*h⁻¹ = y := by
  let K := F ⊓ (F.map f).comap ((MulAut.conj g).toMonoidHom.comp f)
  have sub : K ≤ F := inf_le_left
  have hK : Finite K := Finite.of_injective _ (inclusion_injective sub)
  obtain ⟨h,hh⟩ := marking K F hK fin g (fun _ hx => hx.2)
  exact ⟨h,fun x hx y hy e => hh x ⟨hx,⟨y,hy,e.symm⟩⟩ y hy e⟩

/-- A step expressed using vertex stabilizers. Only those stabilizers
need the variety bound. Their old subsets are given directly by their
coordinates. No external-conjugator or retraction assumption occurs. -/
theorem vertex_step (s : Size) (f : H →* G) (hist : History s.c s.p H)
    (onto : Function.Surjective f)
    (embeds : ∀ F : Subgroup H, Finite F → Set.InjOn f F)
    (marking : ∀ K L : Subgroup H, Finite K → Finite L → ∀ g : G,
      (∀ x ∈ K, g*f x*g⁻¹ ∈ L.map f) →
      ∃ h : H, ∀ x ∈ K, ∀ y ∈ L, g*f x*g⁻¹ = f y → h*x*h⁻¹ = y)
    (birth : ∀ F : Subgroup G, Finite F →
      (¬ ∃ K : Subgroup H, Finite K ∧ ∃ g : G, (K.map f).map (MulAut.conj g).toMonoidHom = F) →
      ∃! v : X, ∀ x ∈ F, x • v = v)
    (groups : ∀ v : X, V s.c s.p (MulAction.stabilizer G v))
    (models : ∀ v : X, let Q := MulAction.stabilizer G v
      (∃ K : Subgroup G, K ≤ Q ∧ ∀ B : Subgroup G, B ≤ Q → (Old f B ↔ B ≤ K)) ∨
      ∃ (K : Type) (_ : Group K) (_ : Finite K) (α : Cp s →* MulAut K)
        (e : PairQ s α ≃* Q) (w : G),
        (∀ k : K, w*(e (inl k)).val*w⁻¹ = (e (inl k)).val) ∧
        w*(e (inr (gen s true))).val*w⁻¹ = (e (inr (gen s false))).val ∧
        ∀ B : Subgroup (PairQ s α),
          Old f (B.map (Q.subtype.comp e.toMonoidHom)) ↔
          ∃ u, AxisGen s u ∧ ∀ x ∈ B, x.right ∈ zpowers u) :
    Step s.c s.p f := by
  have fixed (F : Subgroup G) (fin : Finite F) (bad : ¬ Old f F) :=
    birth F fin (mt (old_subgroup onto F).mpr bad)
  refine ⟨onto,?_,embeds,restrict_marked f marking,?_⟩
  · intro F fin
    by_cases h : Old f F
    · obtain ⟨B,hB,le⟩ := h
      exact variety_sub _ _ le (variety_image B f (history_variety hist B hB))
    obtain ⟨v,hv,_⟩ := fixed F fin h
    exact variety_sub F _ (fun x hx => hv x hx) (groups v)
  intro F fin bad
  obtain ⟨v,hv,_⟩ := fixed F fin bad
  let Q := MulAction.stabilizer G v
  refine ⟨Q,(groups v).1,fun x hx => hv x hx,?_,?_⟩
  · intro A sub g conj out
    apply intersection_old v (g⁻¹ • v) (fun e => out (inv_smul_eq_iff.mp e).symm)
      (groups v).1 _ A (fun _ hx => sub hx)
    · intro x hx
      rw [eq_inv_smul_iff,← mul_smul,← mul_smul]
      exact conj _ hx
    intro B hb hn fix w fw
    obtain ⟨z,_,uniq⟩ := fixed B hb hn
    exact (uniq w fw).trans (uniq v fix).symm
  rcases models v with ⟨K,le,old⟩|⟨K,_,_,α,e,w,hw,sw,old⟩
  · refine Or.inl ⟨K,(old K le).mpr le_rfl,?_⟩
    rintro x hx ⟨B,hB,sub⟩
    have h : zpowers x ≤ Q := zpowers_le.mpr hx
    exact (old _ h).mp ⟨B,hB,zpowers_le.mpr (sub rfl)⟩ (mem_zpowers x)
  apply Or.inr
  apply pair_branch s α Q e _ w hw sw
  intro T
  rw [pair_designated]
  have loc := old (closure T)
  rw [MonoidHom.map_closure] at loc
  constructor
  · rintro ⟨B,hB,sub⟩
    obtain ⟨u,hu,h⟩ := loc.mp ⟨B,hB,(closure_le _).mpr sub⟩
    exact ⟨u,hu,fun _ hx => h _ (subset_closure hx)⟩
  rintro ⟨u,hu,sub⟩
  have le : closure T ≤ (zpowers u).comap rightHom := (closure_le _).mpr (fun x hx => sub x hx)
  obtain ⟨B,hB,h⟩ := loc.mpr ⟨u,hu,fun _ hx => le hx⟩
  exact ⟨B,hB,fun _ hx => h (subset_closure hx)⟩

end Engel
