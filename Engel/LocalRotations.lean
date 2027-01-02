module

public import Engel.Aligned

@[expose] public section

namespace Engel
open Subgroup

variable {G H X : Type} [Group G] [Group H] [MulAction G X] {f : H →* G}

/-- If the fixed locus of every new finite subgroup is a singleton,
each intersection at two different vertices is old. -/
theorem intersection_old (v w : X) (ne : w ≠ v)
    (finite : Finite (MulAction.stabilizer G v))
    (unique : ∀ F : Subgroup G, Finite F → ¬ Old f F →
      (∀ x ∈ F, x • v = v) → ∀ z : X, (∀ x ∈ F, x • z = z) → z = v)
    (T : Set G) (left : ∀ g ∈ T, g • v = v) (right : ∀ g ∈ T, g • w = w) :
    Old f T := by
  let Q := MulAction.stabilizer G v ⊓ MulAction.stabilizer G w
  have fin : Finite Q := Finite.of_injective _ (inclusion_injective
    (show Q ≤ MulAction.stabilizer G v from inf_le_left))
  have old : Old f Q := by
    by_contra hn
    exact ne (unique Q fin hn (fun _ h => h.1) w (fun _ h => h.2))
  obtain ⟨B,hB,sub⟩ := old
  exact ⟨B,hB,fun g hg => sub (show g ∈ Q from ⟨left g hg,right g hg⟩)⟩

namespace NC

/-- The aligned rotation argument needs just the action at the
specified vertex. No marked lifts or earlier history enter it. -/
theorem rotations_at (s : Size) (v : X)
    (finite : Finite (MulAction.stabilizer G v))
    (unique : ∀ F : Subgroup G, Finite F → ¬ Old f F →
      (∀ x ∈ F, x • v = v) → ∀ z : X, (∀ x ∈ F, x • z = z) → z = v)
    (kind : Designated s f (MulAction.stabilizer G v))
    (power : ∀ x : G, x • v = v → x^s.p = 1)
    (a h : G) (inf : ¬ IsOfFinOrder a) :
    ¬ ∀ i < 8, rotation a h i • v = v ∧ ¬ Old f {rotation a h i} := by
  intro bad
  let Q := MulAction.stabilizer G v
  have mv : a • v ≠ v := fun e => inf (finite_order Q a e)
  have mi : a⁻¹ • v ≠ v := fun e => mv (inv_smul_eq_iff.mp e).symm
  let z : ℕ → Q := fun i => if hi : i < 8 then ⟨rotation a h i,(bad i hi).1⟩ else 1
  have ez (i : ℕ) (hi : i < 8) : (z i).val = rotation a h i := by simp [z,hi]
  let u := fun i => z (i+1)*z i
  let w := fun i => z (i+2)*z i
  have rel (i : ℕ) (hi : i < 6) : a * (u i).val * a⁻¹ = (w i).val := by
    simp only [u,w,coe_mul,ez _ (by omega : i+2 < 8),ez _ (by omega : i+1 < 8),
      ez i (by omega),rotation_product]
  let I : Set ℕ := {i | i < 6}
  have fix (x : Q) : x.val • v = v := x.property
  have oldU : Old f (Q.subtype '' (u '' I)) := by
    apply intersection_old v _ mi finite unique
    · rintro _ ⟨x,_,rfl⟩; exact fix x
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change (u i).val • (a⁻¹ • v) = a⁻¹ • v
    rw [eq_inv_smul_iff,← mul_smul,← mul_smul,rel i hi]
    exact fix _
  have oldW : Old f (Q.subtype '' (w '' I)) := by
    apply intersection_old v _ mv finite unique
    · rintro _ ⟨x,_,rfl⟩; exact fix x
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change (w i).val • (a • v) = a • v
    rw [← rel i hi,mul_smul,inv_smul_smul,mul_smul,fix]
  rcases kind with ⟨K,hK,hk⟩|⟨π,ports⟩
  · have ku (i : ℕ) (hi : i < 6) : (u i).val ∈ K :=
      hk _ (u i).property (old_element oldU ⟨_,⟨i,hi,rfl⟩,rfl⟩)
    have kv : (w 0).val ∈ K :=
      hk _ (w 0).property (old_element oldW ⟨_,⟨0,by decide,rfl⟩,rfl⟩)
    apply (bad 1 (by decide)).2
    rw [← ez 1 (by decide)]
    apply old_element hK
    apply odd_root K (odd s) (power _ (fix _))
    rw [← square_identity (z 0).val (z 1).val (z 2).val]
    exact K.mul_mem (K.mul_mem (ku 0 (by decide)) (K.inv_mem kv)) (ku 1 (by decide))
  obtain ⟨x,hx,hu⟩ := (ports _).mp oldU
  obtain ⟨y,hy,hw⟩ := (ports _).mp oldW
  apply eight s hx hy (fun i => π (z i))
  · intro i hi
    rw [← map_mul]
    exact hu _ ⟨i,hi,rfl⟩
  · intro i hi
    rw [← map_mul]
    exact hw _ ⟨i,hi,rfl⟩
  intro i hi t haxis ht
  have ho := (ports {z i}).mpr ⟨t,haxis,by rintro _ rfl; exact ht⟩
  rw [Set.image_singleton,coe_subtype,ez i hi] at ho
  exact (bad i hi).2 ho

end NC
end Engel
