module

public import Engel.Retraction
public import Engel.Diagonal

@[expose] public section

namespace Engel
open Subgroup
variable {G : Type} [Group G]

def historical (f g : G) : ℕ → G
  | 0 => f
  | i+1 => historical f g i * g * (historical f g i)⁻¹ * g⁻¹

theorem historical_eq (f g : G) (i : ℕ) :
    historical f g (i+1) = W g f (i+1) * g⁻¹ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [historical,ih]
    conv_rhs => rw [W]
    group

theorem historical_law (i : ℕ) :
    (∀ f g : G, historical f g (i+1) = 1) ↔ Law (i+1) G := by
  simp only [law_iff,historical_eq,mul_inv_eq_one]
  exact forall_comm

theorem variety_pi {ι : Type} [Finite ι] {H : ι → Type} [∀ i, Group (H i)]
    {c p : ℕ} (v : ∀ i, V c p (H i)) : V c p (∀ i, H i) := by
  have : ∀ i, Finite (H i) := fun i => (v i).1
  refine ⟨inferInstance,eq_bot_iff.mpr ?_,fun x => funext fun i => ?_⟩
  · intro x hx
    apply mem_bot.mpr
    funext i
    let f : (∀ i, H i) →* H i :=
      { toFun := fun a => a i, map_one' := rfl, map_mul' := fun _ _ => rfl }
    exact class_map f (v i).2.1 hx
  exact (Pi.pow_apply x p i).trans ((v i).2.2 (x i))

theorem fg_comm_torsion (A : Type) [CommGroup A] [Group.FG A]
    (tors : ∀ x : A, IsOfFinOrder x) : Finite A := by
  classical
  obtain ⟨S,hS,fin⟩ := Group.fg_iff.mp (inferInstance : Group.FG A)
  let p := ∏ x ∈ fin.toFinset, orderOf x
  have hp : 0 < p := Finset.prod_pos (fun x _ => orderOf_pos_iff.mpr (tors x))
  have bound (x : A) : x^p = 1 := by
    have hx : x ∈ closure (S : Set A) := by rw [hS]; trivial
    induction hx using closure_induction with
    | mem y hy => exact orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.mpr hy))
    | one => exact one_pow p
    | mul x y _ _ h k => rw [mul_pow,h,k,mul_one]
    | inv x _ h => rw [inv_pow,h,inv_one]
  exact Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp.ne')
    (card_dvd_exponent_pow_rank' A bound))

theorem nil_torsion_finite (H : Type) [Group H] [Group.IsNilpotent H] :
    Group.FG H → (∀ x : H, IsOfFinOrder x) → Finite H := by
  apply Group.nilpotent_center_quotient_ind (P := fun K _ _ =>
    Group.FG K → (∀ x : K, IsOfFinOrder x) → Finite K) H
  case hbase => intro K _ _ _ _; infer_instance
  case hstep =>
    intro K _ _ ih fg tors
    have fin : Finite (K ⧸ center K) := by
      have sur := QuotientGroup.mk'_surjective (center K)
      apply ih (Group.fg_of_surjective sur)
      intro x
      obtain ⟨y,rfl⟩ := sur x
      obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (tors y)
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,e,map_one]⟩
    have fi : (center K).FiniteIndex := finiteIndex_iff_finite_quotient.mpr fin
    let : CommGroup (center K) :=
      { (inferInstance : Group (center K)) with
        mul_comm := fun x y => Subtype.ext (mem_center_iff.mp y.property x) }
    refine (finite_iff_finite_and_finiteIndex (center K)).mpr ⟨fg_comm_torsion (center K) ?_,fi⟩
    intro x
    obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp (tors x.val)
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext e⟩

theorem cyclic_locally_nilpotent [IsCyclic G] : LocallyNilpotent G := by
  intro H _
  let : CommGroup H := IsCyclic.commGroup
  exact nilpotent_iff_lowerCentralSeries.mpr
    ⟨1,lowerCentralSeries_one_eq_bot_iff.mpr inferInstance⟩

end Engel
