module

public import Engel.VertexPaths

@[expose] public section

namespace Engel.Cayley
open FreeGroup

theorem tree_cover : tree.CompactCover := by
  let K := ⋃ g ∈ {g : Words | span 1 g ≤ unit}, arc (vertex 1) (vertex g)
  have compact : IsCompact K := (movers _).isCompact_biUnion fun _ _ => arc_compact _ _
  refine ⟨K,compact,fun p => ?_⟩
  change Point at p
  obtain ⟨x,h⟩ := base_ray p
  obtain ⟨a,b,l,r⟩ := edge_cover 1 x p h
  have m : span 1 (a⁻¹*b) ≤ unit := by
    unfold span steps
    rw [inv_one,one_mul]
    exact mul_le_of_le_one_left unit_pos.le (by exact_mod_cast l)
  refine ⟨a⁻¹,Set.mem_biUnion (show a⁻¹*b ∈ {g | span 1 g ≤ unit} from m) ?_⟩
  change dist (vertex 1) (a⁻¹ • (p : Point)) + dist (a⁻¹ • (p : Point)) (vertex (a⁻¹*b)) =
    dist (vertex 1) (vertex (a⁻¹*b))
  rw [← shift_iso a,← shift_iso a (a⁻¹ • (p : Point)),← shift_iso a (vertex 1) (vertex (a⁻¹*b)),
    vertex_mul,vertex_mul,mul_one,mul_inv_cancel_left,smul_inv_smul]
  exact r

theorem tree_disp (a : Words) : tree.disp a tree.base = span 1 a := by
  change dist (vertex 1) (a • vertex 1) = _
  rw [vertex_mul,mul_one,vertex_dist]

theorem tree_geometry : Geometry tree := by
  have f (R : ℝ) : {g : tree.G | tree.disp g tree.base ≤ R}.Finite := by
    change {g : Words | tree.disp g tree.base ≤ R}.Finite
    simp only [tree_disp]
    exact movers R
  refine ⟨Stage.proper_space_of_moves _ f tree_cover,Stage.proper_action_of_moves _ f,
    tree_cover,tree_segments,?_⟩
  change Hyperbolic Point _
  intro a b c x
  linarith [Point.hyp a b c x]

theorem tree_short (i : Bool) : tree.disp (FreeGroup.of i) tree.base = 2*10^31 := by
  rw [tree_disp,span,steps,inv_one,one_mul,FreeGroup.norm_of,Nat.cast_one,one_mul]; rfl

theorem tree_free (a : Words) (h : IsOfFinOrder a) : a = 1 := by
  obtain ⟨n,p,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact (pow_left_injective p.ne') (e.trans (one_pow n).symm)

end Engel.Cayley
