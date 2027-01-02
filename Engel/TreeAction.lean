module

public import Engel.TreeSpan

@[expose] public section

namespace Engel.Cayley
open FreeGroup

noncomputable def shift (g : Words) (p : Point) : Point where
  f x := p.f (g⁻¹*x)
  tri a b := (span_mul g⁻¹ a b).symm.le.trans (p.tri _ _)
  active := by
    obtain ⟨i,j,k⟩ := p.active
    refine ⟨g*i,g*j,fun x => ?_⟩
    rw [inv_mul_cancel_left,inv_mul_cancel_left,← span_mul g⁻¹ x (g*i),← span_mul g⁻¹ x (g*j),
      inv_mul_cancel_left,inv_mul_cancel_left]
    exact k _

noncomputable instance treeAction : MulAction Words Point where
  smul := shift
  one_smul p := by change shift 1 p = p; ext x; simp [shift]
  mul_smul g h p := by change shift (g*h) p = shift g (shift h p); ext x; simp [shift,mul_assoc]

theorem vertex_mul (g x : Words) : g • vertex x = vertex (g*x) := by
  apply Point.ext
  funext y
  change span (g⁻¹*y) x = span y (g*x)
  rw [← span_mul g, mul_inv_cancel_left]

theorem shift_iso (g : Words) (p q : Point) : dist (g • p) (g • q) = dist p q := by
  apply le_antisymm
  · obtain ⟨x,e⟩ := (g • p).attain (g • q)
    rw [← e]
    exact p.bound q (g⁻¹*x)
  obtain ⟨x,e⟩ := p.attain q
  have h := (g • p).bound (g • q) (g*x)
  change q.f (g⁻¹*(g*x)) - p.f (g⁻¹*(g*x)) ≤ _ at h
  rwa [inv_mul_cancel_left,e] at h

noncomputable def tree : Stage where
  G := Words
  grp := inferInstance
  X := Point
  metric := inferInstance
  act := treeAction
  iso := shift_iso
  base := vertex 1

theorem tree_segments : tree.Segments := by
  intro p q t l h
  obtain ⟨v,i,j⟩ := segments p q t l h
  exact ⟨v,Set.mem_univ _,i,j⟩

theorem between (p q x y : Point) (a : dist x p + dist p y = dist x y)
    (b : dist x q + dist q y = dist x y) (l : dist x p ≤ dist x q) :
    dist p q = dist x q - dist x p := by
  rcases le_max_iff.mp (p.four q x y) with h|h <;>
    linarith [dist_triangle x p q,dist_comm p x,dist_comm q y,dist_comm q x]

theorem base_ray (p : Point) : ∃ x, dist (vertex 1) p + dist p (vertex x) =
    dist (vertex 1) (vertex x) := by
  obtain ⟨x,h⟩ := p.tight 1
  exact ⟨x,by rw [vertex_dist,vertex_left,vertex_right,h]⟩

end Engel.Cayley
