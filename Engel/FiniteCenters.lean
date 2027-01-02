module

public import Engel.Crossing

@[expose] public section

namespace Engel
open Subgroup

namespace Stage
variable {Y : Stage} {D : ℝ}

/-- The midpoint of a longest orbit chord is moved by at most 4D by
every member of the subgroup. No properness or compactness is needed. -/
theorem finite_center (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (F : Subgroup Y.G) (fin : Finite F) : ∃ z, ∀ g ∈ F, Y.disp g z ≤ 4*D := by
  let x := Y.base
  let := Fintype.ofFinite F
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image
    (fun g : F => dist x (g.val • x)) Finset.univ_nonempty
  let g := a.val
  have hg : g ∈ F := a.property
  have h (b : Y.G) (hb : b ∈ F) : dist x (b • x) ≤ dist x (g • x) :=
    ha ⟨b,hb⟩ (Finset.mem_univ _)
  let y := g • x
  let d := dist x y
  have hd : 0 ≤ d := dist_nonneg
  obtain ⟨z,_,hx,hy⟩ := seg x y (d/2) (by positivity) (by change d/2 ≤ d; linarith)
  have he : dist y z = d/2 := by rw [dist_comm,hy]; unfold d; ring
  have bound (q : Y.X) (r : ℝ) (a : dist x q ≤ r) (b : dist y q ≤ r) :
      dist z q ≤ r - d/2 + 2*D := by
    have e := hyp x y q z
    rcases le_total (gp x q z) (gp y q z) with k|k
    · rw [min_eq_left k] at e
      unfold gp at e
      unfold d at *
      linarith [dist_comm z x,dist_comm z y]
    rw [min_eq_right k] at e
    unfold gp at e
    unfold d at *
    linarith [dist_comm z x,dist_comm z y]
  have near (a : Y.G) (ha : a ∈ F) : dist z (a • x) ≤ d/2 + 2*D := by
    have e : dist y (a • x) ≤ d := by
      change dist (g • x) (a • x) ≤ d
      rw [← Y.iso g⁻¹,inv_smul_smul,← mul_smul]
      exact h _ (F.mul_mem (F.inv_mem hg) ha)
    linarith [bound (a • x) d (h _ ha) e]
  refine ⟨z,fun a ha => ?_⟩
  have p : dist x (a • z) ≤ d/2 + 2*D := by
    rw [← Y.iso a⁻¹,inv_smul_smul,dist_comm]
    exact near _ (F.inv_mem ha)
  have q : dist y (a • z) ≤ d/2 + 2*D := by
    change dist (g • x) (a • z) ≤ _
    rw [← Y.iso a⁻¹,inv_smul_smul,← mul_smul,dist_comm]
    exact near _ (F.mul_mem (F.inv_mem ha) hg)
  unfold disp
  linarith [bound (a • z) _ p q]

end Stage

namespace Exterior
variable {Y Z : Stage} {s U D : ℝ} {f : Y.G →* Z.G} (C : Exterior Y Z f s U)

/-- Only small base movements must remain small after rescaling. -/
theorem centers_of_base (seg : Y.Segments) (hyp : Hyperbolic Y.X D)
    (ι : Y.X → C.V) (outside : ∀ x, C.exterior (C.project (ι x)))
    (short : ∀ g x, Y.disp g x ≤ 4*D → dist (ι x) (g • ι x) ≤ 2*s) :
    C.Centers := by
  intro F fin
  obtain ⟨x,hx⟩ := Stage.finite_center seg hyp F fin
  exact ⟨ι x,outside x,fun g hg => short g x (hx _ hg)⟩

namespace Apices
variable {C} (P : C.Apices)

/-- A new finite subgroup fixes a unique apex. The crossing point of
a chord between two distinct fixed apices is exterior to every ball. -/
theorem fixed_node (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (invariant : ∀ g : Z.G, ∀ v ∈ P.nodes, g • v ∈ P.nodes)
    (F : Subgroup Z.G) [Finite F] (hn : ¬ Old f F) :
    ∃! v : P.nodes, ∀ g ∈ F, g • v.val = v.val := by
  have internal (x : Z.X) (low : ∀ g ∈ F, Z.disp g x ≤ 8*s) : ¬ C.exterior x := by
    intro ext
    obtain ⟨w,rfl⟩ := C.onto x
    obtain ⟨_,_,_,_,o⟩ := C.lift_finite hs w ext F low
    exact hn o
  obtain ⟨x,hx⟩ := Stage.finite_center seg hyp F inferInstance
  obtain ⟨v,hv⟩ := P.interior_node (internal x fun g hg => by linarith [hx g hg])
  have fix (g : Z.G) (hg : g ∈ F) : g • v.val = v.val := by
    let w : P.nodes := ⟨g • v.val,invariant g _ v.property⟩
    by_contra e
    have b := P.apart v w (fun eq => e (congrArg Subtype.val eq.symm))
    change 2*P.R + 20*s ≤ dist v.val (g • v.val) at b
    have he := hx g hg
    unfold Stage.disp at he
    linarith [dist_triangle v.val x (g • v.val),dist_triangle x (g • x) (g • v.val),
      Z.iso g x v.val,dist_comm x v.val]
  refine ⟨v,fix,fun w hw => ?_⟩
  by_contra ne
  have a := P.apart w v ne
  have r := P.positive
  obtain ⟨y,_,hy,hy'⟩ := seg w.val v.val P.R r.le (by linarith)
  apply internal y
  · intro g hg
    have e := Stage.segment_move hyp g w.val v.val y (by linarith)
      (show Z.disp g w.val ≤ 0 by rw [Stage.disp,hw _ hg,dist_self])
      (by rw [Stage.disp,fix _ hg,dist_self])
    linarith
  apply (P.outside_iff _).mpr
  intro u
  by_cases hu : w = u
  · rw [← hu,dist_comm,hy]
  linarith [P.apart w u hu,dist_triangle w.val y u.val]

theorem external_old (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (invariant : ∀ g : Z.G, ∀ v ∈ P.nodes, g • v ∈ P.nodes)
    (v : P.nodes) (F : Subgroup Z.G) [Finite F] (fix : ∀ x ∈ F, x • v.val = v.val)
    (g : Z.G) (conj : ∀ x ∈ F, (g*x*g⁻¹) • v.val = v.val)
    (ne : g • v.val ≠ v.val) : Old f F := by
  by_contra hn
  obtain ⟨u,_,unique⟩ := P.fixed_node hs seg hyp hd invariant F hn
  let w : P.nodes := ⟨g⁻¹ • v.val,invariant g⁻¹ _ v.property⟩
  have h : w = u := by
    apply unique
    intro x hx
    apply MulAction.injective g
    change g • (x • g⁻¹ • v.val) = g • g⁻¹ • v.val
    rw [smul_inv_smul,← mul_smul,← mul_smul,conj x hx]
  have he : g⁻¹ • v.val = v.val := congrArg Subtype.val (h.trans (unique v fix).symm)
  exact ne (by rw [← he,smul_inv_smul,he])

end Apices
end Exterior
end Engel
