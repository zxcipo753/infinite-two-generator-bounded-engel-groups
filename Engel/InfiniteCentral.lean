module

public import Engel.Powers
public import Engel.History

@[expose] public section

namespace Engel
open Subgroup

variable {G : Type} [Group G] {k p : ℕ}

theorem e_shift (x g : G) (n : ℕ) : e (e x g 1) g n = e x g (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [e,ih]; rfl

theorem infinite_fixed (law : Law k G) (H : Subgroup G) [Infinite H] (g : G)
    (hg : ∀ x ∈ H, g⁻¹*x*g ∈ H) :
    Infinite ↥(H ⊓ centralizer {g} : Subgroup G) := by
  constructor
  intro small
  have fiber (y : G) : {x | x ∈ H ∧ e x g 1 = y}.Finite := by
    rcases (Set.eq_empty_or_nonempty {x | x ∈ H ∧ e x g 1 = y}) with h|⟨a,ha⟩
    · rw [h]; exact Set.finite_empty
    apply ((Set.finite_coe_iff.mp small).image (fun z => z*a)).subset
    rintro x ⟨hx,h⟩
    refine ⟨x*a⁻¹,⟨H.mul_mem hx (H.inv_mem ha.1),mem_centralizer_singleton_iff.mpr ?_⟩,
      inv_mul_cancel_right _ _⟩
    have eq := h.trans ha.2.symm
    simp only [e] at eq
    have eq' : g⁻¹*x*a⁻¹ = x*a⁻¹*g⁻¹ := by
      calc
        _ = x * (x⁻¹*g⁻¹*x*g) * g⁻¹ * a⁻¹ := by group
        _ = _ := by rw [eq]; group
    calc
      _ = g * (g⁻¹*x*a⁻¹) * g := by group
      _ = _ := by rw [eq']; group
  have finite (n : ℕ) : {x | x ∈ H ∧ e x g n = 1}.Finite := by
    induction n with
    | zero =>
      exact (Set.finite_singleton (1 : G)).subset fun _ h => h.2
    | succ n ih =>
      apply (ih.biUnion (fun y _ => fiber y)).subset
      rintro x ⟨hx,h⟩
      refine Set.mem_iUnion₂.mpr ⟨e x g 1,⟨?_,by rw [e_shift,h]⟩,hx,rfl⟩
      rw [e,e,mul_assoc,mul_assoc,← mul_assoc g⁻¹]
      exact H.mul_mem (H.inv_mem hx) (hg _ hx)
  exact (inferInstance : Infinite H).not_finite ((finite k).subset
    (show (H : Set G) ⊆ _ from fun x hx => ⟨hx,law x g⟩)).to_subtype

theorem central_grow (law : Law k G) (H : Subgroup G) [Infinite (centralizer (H : Set G))]
    (g : G) (hg : g ∈ normalizer (H : Set G)) :
    Infinite (centralizer ((H ⊔ zpowers g : Subgroup G) : Set G)) := by
  have norm (x : G) (hx : x ∈ centralizer (H : Set G)) :
      g⁻¹*x*g ∈ centralizer (H : Set G) := by
    apply mem_centralizer_iff.mpr
    intro y hy
    have hc := mem_centralizer_iff.mp hx _ ((mem_normalizer_iff.mp hg y).mp hy)
    calc
      _ = g⁻¹*(g*y*g⁻¹*x)*g := by group
      _ = _ := by rw [hc]; group
  have inf := infinite_fixed law _ g norm
  apply Set.infinite_coe_iff.mpr
  apply (Set.infinite_coe_iff.mp inf).mono
  intro x hx
  apply mem_centralizer_iff.mpr
  have le : H ⊔ zpowers g ≤ centralizer ({x} : Set G) := by
    refine sup_le (fun y hy => mem_centralizer_singleton_iff.mpr
      (mem_centralizer_iff.mp hx.1 _ hy)) (zpowers_le.mpr ?_)
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp hx.2).symm
  exact fun _ hy => mem_centralizer_singleton_iff.mp (le hy)

theorem infinite_centralizer [Infinite G] (hp : p.Prime) (pw : ∀ x : G, x^p = 1)
    (law : Law k G) (F : Subgroup G) [Finite F] : Infinite (centralizer (F : Set G)) := by
  have : Fact p.Prime := ⟨hp⟩
  have pg : IsPGroup p F := fun x => ⟨1,Subtype.ext (by simpa using pw x.val)⟩
  have : Group.IsNilpotent F := pg.isNilpotent
  let T := {K : Subgroup F | Infinite (centralizer (K.map F.subtype : Set G))}
  have base : (⊥ : Subgroup F) ∈ T := by
    change Infinite (centralizer ((⊥ : Subgroup F).map F.subtype : Set G))
    rw [Subgroup.map_bot,centralizer_eq_top_iff_subset.mpr (show ((⊥ : Subgroup G) : Set G) ⊆ center G from
      (bot_le : (⊥ : Subgroup G) ≤ center G))]
    exact Subgroup.topEquiv.infinite_iff.mpr inferInstance
  obtain ⟨K,hK,hmax⟩ := (Set.toFinite T).exists_maximal ⟨_,base⟩
  by_cases he : K = ⊤
  · change Infinite (centralizer (K.map F.subtype : Set G)) at hK
    rwa [he,Subgroup.map_top,range_subtype] at hK
  obtain ⟨g,hg,out⟩ := Set.exists_of_ssubset
    (Group.normalizerCondition_of_isNilpotent K (lt_top_iff_ne_top.mpr he))
  have hn : g.val ∈ normalizer ((K.map F.subtype) : Set G) := by
    have : Finite (K.map F.subtype) := ((Set.toFinite (K : Set F)).image F.subtype).to_subtype
    apply normalizes_finite
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,(mem_normalizer_iff.mp hg _).mp hx,rfl⟩
  have grow : K ⊔ zpowers g ∈ T := by
    change Infinite (centralizer ((K ⊔ zpowers g : Subgroup F).map F.subtype : Set G))
    rw [Subgroup.map_sup,MonoidHom.map_zpowers]
    have : Infinite (centralizer (K.map F.subtype : Set G)) := hK
    exact central_grow law _ _ hn
  exact (out (hmax grow le_sup_left (mem_sup_right (mem_zpowers g)))).elim

end Engel
