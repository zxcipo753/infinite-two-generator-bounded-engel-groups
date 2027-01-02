module

public import Engel.Commuting

@[expose] public section

namespace Engel.NC
open Subgroup

variable (s : Size)

theorem odd : Odd s.p := s.prime.odd_of_ne_two (by have := s.bound; have := s.two; omega)

theorem inside (T : Subgroup (U s)) {a b c : U s} (u : b*a ∈ T) (v : c*a ∈ T)
    (w : c*b ∈ T) : b ∈ T := by
  apply odd_root T (odd s) (power s b)
  rw [← square_identity a b c]
  exact T.mul_mem (T.mul_mem u (T.inv_mem v)) w

/-- Products supplied by the eight original rotations. The middle
five elements have square roots inside the two-axis subgroup. -/
theorem eight {x y : U s} (hx : AxisGen s x) (hy : AxisGen s y) (z : ℕ → U s)
    (u : ∀ i < 6, z (i+1)*z i ∈ zpowers x)
    (v : ∀ i < 6, z (i+2)*z i ∈ zpowers y)
    (out : ∀ i < 8, Outside s (z i)) : False := by
  have mid (i : ℕ) (hi : i < 5) : z (i+1) ∈ zpowers x ⊔ zpowers y :=
    inside s _ (mem_sup_left (u i (by omega))) (mem_sup_right (v i (by omega)))
      (mem_sup_left (u (i+1) (by omega)))
  have r (i : ℕ) (hi : i < 5) : z (i+2)*z i ≠ 1 := by
    intro he
    exact out _ (by omega : i+1 < 8) x hx
      (inside s _ (u _ (by omega : i < 6))
        (show z (i+2)*z i ∈ zpowers x by rw [he]; exact one_mem _) (u (i+1) (by omega)))
  by_cases h : Commute x y
  · have top (i : ℕ) (hi : i < 5) := commuting_new s hx hy h (mid _ hi) (out _ (by omega))
    exact r 1 (by decide) (axis_level s hy (v 1 (by decide))
      (mul_mem (top 2 (by decide)) (top 0 (by decide))))
  have vanish (i : ℕ) (hi : i < 3) : z (i+3)*z (i+2) = 1 :=
    (four_products s h (z (i+1)) (z (i+2)) (z (i+3)) (z (i+4)) (mid (i+1) (by omega))
      (u (i+1) (by omega)) (u (i+2) (by omega)) (u (i+3) (by omega))
      (v (i+1) (by omega)) (v (i+2) (by omega))).resolve_right (r (i+1) (by omega))
  apply out 3 (by decide) y hy
  exact inside s _ (a := z 2) (c := z 4)
    (by rw [show z 3*z 2 = 1 from vanish 0 (by decide)]; exact one_mem _)
    (v 2 (by decide))
    (by rw [show z 4*z 3 = 1 from vanish 1 (by decide)]; exact one_mem _)

variable {G H : Type} [Group G] [Group H] {f : H →* G}

/-- Section 3.2 at a single apex. The pair case records exactly which
subsets belong to a designated port under the projection to U. -/
def Designated (f : H →* G) (Q : Subgroup G) : Prop :=
  (∃ K : Subgroup G, Old f K ∧ ∀ x ∈ Q, Old f {x} → x ∈ K) ∨
  (∃ π : Q →* U s, ∀ A : Set Q, Old f (Q.subtype '' A) ↔
    ∃ x, AxisGen s x ∧ ∀ u ∈ A, π u ∈ zpowers x)

theorem old_element {A : Set G} (h : Old f A) {x : G} (hx : x ∈ A) : Old f {x} := by
  obtain ⟨F,hF,sub⟩ := h
  exact ⟨F,hF,Set.singleton_subset_iff.mpr (sub hx)⟩

/-- Lemma 4.5 for the actual rotations in a group with the indicated
last step. A loxodromic letter is used only through its infinite order. -/
theorem aligned (st : Step s.c s.p f) (Q : Subgroup G) [Finite Q]
    (external : ∀ A : Set G, A ⊆ Q → ∀ g : G, (∀ x ∈ A, g*x*g⁻¹ ∈ Q) → g ∉ Q → Old f A)
    (kind : Designated s f Q) (a h : G) (inf : ¬ IsOfFinOrder a) :
    ¬ ∀ i < 8, rotation a h i ∈ Q ∧ ¬ Old f {rotation a h i} := by
  intro bad
  have outside : a ∉ Q := fun ha => inf (finite_order Q a ha)
  let z : ℕ → Q := fun i => if hi : i < 8 then ⟨rotation a h i,(bad i hi).1⟩ else 1
  have ez (i : ℕ) (hi : i < 8) : (z i).val = rotation a h i := by simp [z,hi]
  let u := fun i => z (i+1)*z i
  let v := fun i => z (i+2)*z i
  have rel (i : ℕ) (hi : i < 6) : a * (u i).val * a⁻¹ = (v i).val := by
    simp only [u,v,coe_mul,ez _ (by omega : i+2 < 8),ez _ (by omega : i+1 < 8),
      ez i (by omega),rotation_product]
  let I : Set ℕ := {i | i < 6}
  have sub (A : Set Q) : Q.subtype '' A ⊆ Q := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have oldU : Old f (Q.subtype '' (u '' I)) := by
    apply external _ (sub _) a _ outside
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact (rel i hi).symm ▸ (v i).property
  have oldV : Old f (Q.subtype '' (v '' I)) := by
    apply external _ (sub _) a⁻¹ _ (mt Q.inv_mem_iff.mp outside)
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change a⁻¹ * (v i).val * (a⁻¹)⁻¹ ∈ Q
    rw [← rel i hi,inv_inv,mul_assoc a,inv_mul_cancel_left,inv_mul_cancel_right]
    exact (u i).property
  rcases kind with ⟨K,hK,hk⟩|⟨π,ports⟩
  · have ku (i : ℕ) (hi : i < 6) : (u i).val ∈ K :=
      hk _ (u i).property (old_element oldU ⟨_,⟨i,hi,rfl⟩,rfl⟩)
    have kv : (v 0).val ∈ K :=
      hk _ (v 0).property (old_element oldV ⟨_,⟨0,by decide,rfl⟩,rfl⟩)
    apply (bad 1 (by decide)).2
    rw [← ez 1 (by decide)]
    apply old_element hK
    apply odd_root K (odd s)
    · exact congrArg Q.subtype ((st.finite_groups Q inferInstance).2.2 (z 1))
    rw [← square_identity (z 0).val (z 1).val (z 2).val]
    exact K.mul_mem (K.mul_mem (ku 0 (by decide)) (K.inv_mem kv)) (ku 1 (by decide))
  obtain ⟨x,hx,hu⟩ := (ports _).mp oldU
  obtain ⟨y,hy,hv⟩ := (ports _).mp oldV
  apply eight s hx hy (fun i => π (z i))
  · intro i hi
    rw [← map_mul]
    exact hu _ ⟨i,hi,rfl⟩
  · intro i hi
    rw [← map_mul]
    exact hv _ ⟨i,hi,rfl⟩
  intro i hi t haxis ht
  have ho := (ports {z i}).mpr ⟨t,haxis,by rintro _ rfl; exact ht⟩
  rw [Set.image_singleton,coe_subtype,ez i hi] at ho
  exact (bad i hi).2 ho

end Engel.NC
