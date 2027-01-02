module

public import Engel.SideExpansion

@[expose] public section

namespace Engel.Stage.Rotors
open Subgroup
variable {Y : Stage} {D ρ : ℝ} {R : Y.Rotors D ρ}
  {S : Set Y.G} {x y o : Y.X}

theorem Balanced.global_bound (h : R.Balanced (normalClosure S) x o y)
    (start : R.Origin) (cut : ∀ u : Y.X, Wind.CutsFrom u D)
    (loc : ∀ g ∈ S, ∃ a ∈ R.A, g ∈ R.N a) (g : Y.G) (hg : g ∈ normalClosure S) :
    dist x y ≤ dist x (g • y) + 100*D := by
  let W := h.initial (exhaust start (cut Y.base) S loc)
  have l : x ∈ W.O := ⟨1,one_mem _,x,Or.inl (Or.inl rfl),one_smul _ _⟩
  have r : y ∈ W.O := ⟨1,one_mem _,y,Or.inl (Or.inr rfl),one_smul _ _⟩
  obtain ⟨n,m⟩ := Wind.all_layers l (cut x) loc hg
  obtain ⟨k,hk,e⟩ := Wind.strip_layers l r m
  exact (h.inside hk).trans (add_le_add_left e _)

theorem approximate_minimum {G : Type} [Group G] (H : Subgroup G) (f : G → ℝ)
    (pos : ∀ g, 0 ≤ f g) (hd : 0 < D) :
    ∃ g ∈ H, ∀ k ∈ H, f g ≤ f k + D := by
  have b : BddBelow (f '' (H : Set G)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact pos g
  obtain ⟨_,⟨g,hg,rfl⟩,e⟩ := exists_lt_of_csInf_lt
    (show (f '' (H : Set G)).Nonempty from ⟨_,1,one_mem _,rfl⟩)
    (lt_add_of_pos_right (sInf (f '' (H : Set G))) hd)
  refine ⟨g,hg,fun k hk => ?_⟩
  linarith [csInf_le b (show f k ∈ f '' (H : Set G) from ⟨k,hk,rfl⟩)]

/-- The first two representatives are fixed before the third orbit
is specified. The estimate is simultaneous for both distances. -/
theorem joint_representatives (start : R.Origin) (cut : ∀ u : Y.X, Wind.CutsFrom u D)
    (loc : ∀ g ∈ S, ∃ a ∈ R.A, g ∈ R.N a)
    (sub : ∀ a ∈ R.A, R.N a ≤ normalClosure S) (x o : Y.X) :
    ∃ g ∈ normalClosure S, ∀ y : Y.X, ∃ k ∈ normalClosure S, ∀ j ∈ normalClosure S,
       dist x (k • y) ≤ dist x (j • y) + 100*D ∧
       dist (g • o) (k • y) ≤ dist (g • o) (j • y) + 100*D := by
  let J := normalClosure S
  obtain ⟨g,hg,q⟩ := approximate_minimum J (fun g => dist x (g • o))
    (fun _ => dist_nonneg) R.delta
  refine ⟨g,hg,fun y => ?_⟩
  obtain ⟨k,hk,m⟩ := approximate_minimum J
    (fun k => dist x (k • y) + dist (g • o) (k • y))
    (fun _ => add_nonneg dist_nonneg dist_nonneg) R.delta
  have h : R.Balanced J x (g • o) (k • y) := by
    refine ⟨sub,fun a ha => ?_,fun a ha => ?_⟩
    · rw [← mul_smul]; exact q _ (J.mul_mem ha hg)
    rw [← mul_smul]; exact m _ (J.mul_mem ha hk)
  refine ⟨k,hk,fun j hj => ?_⟩
  have t := J.mul_mem hj (J.inv_mem hk)
  have u := h.global_bound start cut loc _ t
  have v := h.swap.global_bound start cut loc _ t
  rw [mul_smul,inv_smul_smul] at u v
  exact ⟨u,v⟩

end Engel.Stage.Rotors
