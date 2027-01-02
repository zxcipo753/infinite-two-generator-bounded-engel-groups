module

public import Engel.ConeStep

@[expose] public section

namespace Engel.ConeAction
open Subgroup NC SemidirectProduct

variable {Y Z : Stage} {f : Y.G →* Z.G} {L : ℝ} {r : Size}
    (A : ConeAction Y Z f L (10^35))
    [ProperSpace Z.X] [ProperlyDiscontinuousSMul Z.G Z.X]

theorem node_conclusions (hl : 1 ≤ L) (compatible : ∀ v, A.Compatible v r)
    (floor : A.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8)) (v : A.nodes) :
    (∃ g : Z.G, g • v.val = v.val ∧ g^r.p = 1 ∧ ¬ Old f {g}) ∧
    (∀ a h : Z.G, ¬IsOfFinOrder a →
      ¬ ∀ i < 8, rotation a h i • v.val = v.val ∧ ¬ Old f {rotation a h i}) ∧
    (∀ g : Z.G, g • v.val = v.val → ¬Old f {g} →
      ∀ w : A.nodes, g • w.val = w.val → v = w) := by
  let b : ℕ := 10^15
  have hb : 0 < b := by unfold b; decide
  have high : b ≤ 10^29 := by unfold b; decide
  have h : 0 < (b:ℝ) := by positivity
  have le : 8*(b:ℝ) ≤ 10*b := by linarith
  have hd : (10:ℝ)^8 ≤ b := by unfold b; norm_num
  have pos : 0 < L := by linarith
  have scale : 4*(10:ℝ)^8 ≤ L*(2*b) := (by unfold b; norm_num : 4*(10:ℝ)^8 ≤ 2*b).trans
    (le_mul_of_one_le_left (by positivity) hl)
  have model := fun v => A.model_of_compatible v (compatible v)
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap b high) (A.model_lifts model) floor
  have cen := A.centers pos hb (room high) le seg hyp scale
  let Q := MulAction.stabilizer Z.G v.val
  have fin : Finite Q := (A.apex_variety hist v (compatible v)).1
  have external (T : Set Z.G) (sub : T ⊆ Q) (g : Z.G)
      (conj : ∀ x ∈ T, g*x*g⁻¹ ∈ Q) (out : g ∉ Q) : Old f T := by
    have l : closure T ≤ Q := (closure_le _).mpr sub
    have : Finite (closure T) := Finite.of_injective _ (inclusion_injective l)
    have l' : closure T ≤ Q.comap (MulAut.conj g).toMonoidHom :=
      (closure_le _).mpr fun x hx => conj x hx
    obtain ⟨B,hB,old⟩ := P.external_old h seg' hyp' hd A.preserved v (closure T)
      (fun _ hx => l hx) g (fun _ hx => l' hx) out
    exact ⟨B,hB,fun _ hx => old (subset_closure hx)⟩
  have des : Designated r f Q ∧ P.HasModel v r.p := by
    obtain ⟨K,k,finK,α,kind⟩ := model v
    rcases kind with nm|nm <;> obtain ⟨m⟩ := nm
    · exact ⟨Or.inl (axial_branch r α _ m.down
        (A.old_model pos hb (room high) (Bounds.cutoff_gap b high) model floor
          seg hyp scale seg' hyp' hd m)),
        r,rfl,K,k,finK,α,Or.inl ⟨m.embedding,m.j,m.injective,m.range_eq,m.commute,
          fun x => (m.down x).property⟩⟩
    refine ⟨Or.inr ⟨rightHom.comp m.down.symm.toMonoidHom,?_⟩,
      r,rfl,K,k,finK,α,Or.inr ⟨m.embedding,m.j,m.injective,m.range_eq,m.commute,
        fun x => (m.down x).property⟩⟩
    intro T
    have eq : m.j '' (m.down.symm '' T) = Q.subtype '' T := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => congrArg Subtype.val (m.down.apply_symm_apply x))
    rw [← eq,A.old_model pos hb (room high) (Bounds.cutoff_gap b high) model floor
      seg hyp scale seg' hyp' hd m,pair_designated]
    simp only [Set.forall_mem_image]
    rfl
  refine ⟨P.new_at h seg' hyp' hd cen v des.2,
    fun a u inf => aligned r (A.history_step hl compatible floor hist seg hyp seg' hyp')
      Q external des.1 a u inf,?_⟩
  intro g fix new w fix'
  have l : zpowers g ≤ Q := zpowers_le.mpr fix
  have t : zpowers g ≤ MulAction.stabilizer Z.G w.val := zpowers_le.mpr fix'
  have : Finite (zpowers g) := Finite.of_injective _ (inclusion_injective l)
  obtain ⟨u,_,unique⟩ := P.fixed_node h seg' hyp' hd A.preserved (zpowers g)
    (fun old => new (old_element old (mem_zpowers g)))
  exact (unique v (fun _ hx => l hx)).trans (unique w (fun _ hx => t hx)).symm

theorem non_elementary (hl : 1 ≤ L) (compatible : ∀ v, A.Compatible v r)
    (floor : A.LengthFloor) (hist : History r.c r.p Y.G)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X (10^8))
    (seg' : Z.Segments) (hyp' : Hyperbolic Z.X (10^8))
    (two : Nontrivial A.nodes) : ¬ Group.IsVirtuallyCyclic Z.G := by
  intro vc
  have hist' := History.next f hist (A.history_step hl compatible floor hist seg hyp seg' hyp')
  have vc' : Group.IsVirtuallyCyclic (⊤ : Subgroup Z.G) := inferInstance
  obtain ⟨K,fin,contains⟩ := vc_torsion hist' (odd r) ⊤ vc'
  obtain ⟨x,y,ne⟩ := exists_pair_ne A.nodes
  have facts := A.node_conclusions hl compatible floor hist seg hyp seg' hyp'
  obtain ⟨a,ax,ap,an⟩ := (facts x).1
  obtain ⟨b,by',bp,bn⟩ := (facts y).1
  have ak := contains a (mem_top _) (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,r.prime.pos,ap⟩)
  have bk := contains b (mem_top _) (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,r.prime.pos,bp⟩)
  have nk : ¬Old f K := fun old => an (old_element old ak)
  have pos : 0 < L := by linarith
  have hb : 0 < (10:ℕ)^15 := by decide
  have high : (10:ℕ)^15 ≤ 10^29 := by decide
  have h : (0:ℝ) < ((10^15:ℕ):ℝ) := by norm_num
  have le : 8*((10^15:ℕ):ℝ) ≤ 10*((10^15:ℕ):ℝ) := by linarith
  have model := fun v => A.model_of_compatible v (compatible v)
  let P := A.charts pos hb (room high) le h (Bounds.cutoff_gap _ high) (A.model_lifts model) floor
  obtain ⟨z,fix,_⟩ := P.fixed_node h seg' hyp' (by norm_num) A.preserved K nk
  exact ne (((facts x).2.2 a ax an z (fix a ak)).trans ((facts y).2.2 b by' bn z (fix b bk)).symm)

end Engel.ConeAction
