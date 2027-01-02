module

public import Engel.Initial
public import Engel.History

@[expose] public section

/-! Finite Engel groups. If a proper subgroup were self-normalizing,
the Engel condition produces a conjugate meeting it outside its core.
A maximal such intersection has a proper normalizer. Applying the
normalizer condition inside that group enlarges the intersection. -/
namespace Engel
open Subgroup

variable {G : Type} [Group G] {k : ℕ}

theorem normalizer_witness {D H : Subgroup G} (lt : D < H) (nc : NormalizerCondition H) :
    ∃ y ∈ H, y ∈ normalizer (D : Set G) ∧ y ∉ D := by
  have proper : D.subgroupOf H < ⊤ :=
    lt_top_iff_ne_top.mpr (fun e => lt.not_ge (subgroupOf_eq_top.mp e))
  have ext := nc _ proper
  rw [← subgroupOf_normalizer_eq lt.le] at ext
  obtain ⟨y,h,n⟩ := Set.exists_of_ssubset ext
  exact ⟨y,y.property,h,n⟩

theorem escape (law : Law k G) {H : Subgroup G} (proper : H < ⊤)
    (self : normalizer (H : Set G) = H) :
    ∃ g : G, g ∉ H ∧ ∃ a ∈ H, a ∉ H.normalCore ∧ g*a*g⁻¹ ∈ H := by
  have nc : ¬ H ≤ H.normalCore := by
    intro h
    have : H.Normal := (le_antisymm h H.normalCore_le).symm ▸ H.normalCore_normal
    exact proper.ne (self.symm.trans (normalizer_eq_top_iff.mpr this))
  obtain ⟨a,ha,out⟩ := Set.not_subset.mp nc
  obtain ⟨x,_,hx⟩ := Set.exists_of_ssubset proper
  have step (n : ℕ) (he : e x a n ∈ H) :
      ∃ g : G, g ∉ H ∧ g*a*g⁻¹ ∈ H := by
    induction n with
    | zero => exact (hx he).elim
    | succ n ih =>
      by_cases h : e x a n ∈ H
      · exact ih h
      refine ⟨(e x a n)⁻¹,fun hh => h (H.inv_mem_iff.mp hh),?_⟩
      rw [inv_inv]
      have hh := H.inv_mem (H.mul_mem he (H.inv_mem ha))
      rw [e] at hh
      convert hh using 1
      group
  obtain ⟨g,hg,he⟩ := step k (by rw [law]; exact H.one_mem)
  exact ⟨g,hg,a,ha,out,he⟩

theorem finite_step [Finite G] (law : Law k G)
    (sub : ∀ H : Subgroup G, H < ⊤ → NormalizerCondition H) : NormalizerCondition G := by
  apply normalizerCondition_iff_only_full_group_self_normalizing.mpr
  intro H self
  by_contra ne
  have proper := lt_top_iff_ne_top.mpr ne
  obtain ⟨x,out,a,ha,bad,hx⟩ := escape law proper self
  let C (g : G) := H.comap (MulAut.conj g).toMonoidHom
  let S := {D : Subgroup G | a ∈ D ∧ ∃ g ∉ H, D = H ⊓ C g}
  have nonempty : S.Nonempty := ⟨H ⊓ C x,⟨ha,hx⟩,x,out,rfl⟩
  obtain ⟨D,⟨had,g,hg,eq⟩,mx⟩ := (Set.toFinite S).exists_maximal nonempty
  have le : D ≤ H := eq.le.trans inf_le_left
  have dh : D < H := lt_of_le_of_ne le (by
    intro h
    have ht : H ≤ C g := h.ge.trans (eq.le.trans inf_le_right)
    exact hg (self.le (normalizes_finite H g fun _ hy => ht hy)))
  have dc : D < C g := by
    refine lt_of_le_of_ne (eq.le.trans inf_le_right) ?_
    intro h
    have ht : C g ≤ H := h.ge.trans le
    apply hg
    apply H.inv_mem_iff.mp
    apply self.le
    apply normalizes_finite
    intro y hy
    apply ht
    change g*(g⁻¹*y*(g⁻¹)⁻¹)*g⁻¹ ∈ H
    simpa only [inv_inv,mul_assoc,mul_inv_cancel,mul_one,mul_inv_cancel_left] using hy
  have cp : C g < ⊤ := lt_top_iff_ne_top.mpr (by
    intro e
    exact ne (comap_injective (MulAut.conj g).surjective (e.trans (comap_top _).symm)))
  let N := normalizer (D : Set G)
  have np : N < ⊤ := lt_top_iff_ne_top.mpr (by
    intro et
    have : D.Normal := normalizer_eq_top_iff.mp et
    exact bad ((normal_le_normalCore.mpr le) had))
  obtain ⟨u,hu,un,ud⟩ := normalizer_witness dh (sub H proper)
  obtain ⟨v,hv,vn,vd⟩ := normalizer_witness dc (sub _ cp)
  have kn : H ⊓ N < N := lt_of_le_of_ne inf_le_right (by
    intro h
    exact vd (eq.ge ⟨(h.ge.trans inf_le_left) vn,hv⟩))
  obtain ⟨y,yn,ynk,yk⟩ := normalizer_witness kn (sub N np)
  have outside : y ∉ H := fun h => yk ⟨h,yn⟩
  have inc : H ⊓ N ≤ H ⊓ C y := fun z hz =>
    ⟨hz.1,((mem_normalizer_iff.mp ynk z).mp hz).1⟩
  have below : D ≤ H ⊓ C y := (le_inf le le_normalizer).trans inc
  exact ud (mx ⟨below had,y,outside,rfl⟩ below (inc ⟨hu,un⟩))

theorem finite_nilpotent [Finite G] (law : Law k G) : Group.IsNilpotent G := by
  suffices aux : ∀ n : ℕ, ∀ (H : Type) [Group H] [Finite H], Nat.card H ≤ n →
      Law k H → NormalizerCondition H from
    (Group.isNilpotent_of_finite_tfae.out 1 2 rfl rfl).mpr (aux _ G le_rfl law)
  intro n
  induction n with
  | zero =>
    intro H _ _ h
    exact ((Nat.card_pos (α := H)).not_ge h).elim
  | succ n ih =>
    intro H _ _ h hl
    apply finite_step hl
    intro K hk
    have lt := card_lt_of_lt hk
    rw [card_top] at lt
    apply ih K (by omega)
    intro x y
    apply K.subtype_injective
    rw [map_e,hl,map_one]

theorem no_finite_image [Group.IsPerfect G] (law : Law k G) {H : Type} [Group H] [Finite H]
    (f : G →* H) (hf : Function.Surjective f) : Subsingleton H := by
  have := Group.IsPerfect.ofSurjective hf
  by_contra! h
  exact Group.IsPerfect.not_isNilpotent H (finite_nilpotent (push_law f hf law))

end Engel
