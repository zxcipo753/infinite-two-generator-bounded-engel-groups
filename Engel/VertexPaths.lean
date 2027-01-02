module

public import Engel.TreeAction

@[expose] public section

namespace Engel.Cayley
open FreeGroup

def arc (x y : Point) := {z | dist x z + dist z y = dist x y}

theorem arc_compact (x y : Point) : IsCompact (arc x y) := by
  let I := Set.Icc (0:ℝ) (dist x y)
  choose f a b using (fun t : I => segments x y t t.property.1 t.property.2)
  have bt (t : I) : dist x (f t) + dist (f t) y = dist x y := by rw [a,b]; ring
  have iso : Isometry f := by
    apply Isometry.of_dist_eq
    intro u v
    change dist (f u) (f v) = |u.val-v.val|
    rcases le_total u.val v.val with l|l
    · rw [between _ _ _ _ (bt u) (bt v) (by rw [a,a]; exact l),a,a,abs_of_nonpos
        (sub_nonpos.mpr l)]; ring
    rw [dist_comm,between _ _ _ _ (bt v) (bt u) (by rw [a,a]; exact l),a,a,
      abs_of_nonneg (sub_nonneg.mpr l)]
  have eq : arc x y = Set.range f := by
    apply Set.Subset.antisymm
    · intro p hp
      change dist x p + dist p y = dist x y at hp
      let t : I := ⟨dist x p,dist_nonneg,by linarith [dist_nonneg (x := p) (y := y)]⟩
      have d : dist x (f t) = dist x p := a t
      exact ⟨t,dist_eq_zero.mp (by rw [between _ _ _ _ (bt t) hp d.le,d,sub_self])⟩
    rintro _ ⟨t,rfl⟩; exact bt t
  rw [eq]
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  exact isCompact_range iso.continuous

theorem word_point (x y : Words) (n : ℕ) (hn : n ≤ steps x y) :
    ∃ v : Words, steps x v = n ∧ steps v y = steps x y - n := by
  let s := (x⁻¹*y).toWord
  let v := x * mk (s.take n)
  have len : s.length = steps x y := rfl
  have l : steps x v ≤ n := by
    unfold steps v
    rw [inv_mul_cancel_left]
    exact norm_mk_le.trans (by rw [List.length_take]; exact min_le_left _ _)
  have eq : y = v * mk (s.drop n) := by
    unfold v; rw [mul_assoc,mul_mk,List.take_append_drop]; unfold s; rw [mk_toWord,mul_inv_cancel_left]
  have r : steps v y ≤ steps x y - n := by
    have i : v⁻¹*y = mk (s.drop n) := by exact inv_mul_eq_iff_eq_mul.mpr eq
    rw [steps,i]
    exact norm_mk_le.trans (by rw [List.length_drop,len])
  have := steps_tri x v y
  exact ⟨v,by omega,by omega⟩

theorem edge_cover (x y : Words) (p : Point) (hp : p ∈ arc (vertex x) (vertex y)) :
    ∃ a b, steps a b ≤ 1 ∧ p ∈ arc (vertex a) (vertex b) := by
  induction k : steps x y generalizing x with
  | zero =>
    exact ⟨x,y,k.le.trans (by decide),hp⟩
  | succ n ih =>
    obtain ⟨a,l,r⟩ := word_point x y 1 (by omega)
    have mid : dist (vertex x) (vertex a) + dist (vertex a) (vertex y) =
        dist (vertex x) (vertex y) := by
      rw [vertex_dist,vertex_dist,vertex_dist,span,span,span,l,r,k,Nat.succ_sub_one]
      push_cast; ring
    rcases le_total (dist (vertex x) p) (dist (vertex x) (vertex a)) with t|t
    · exact ⟨x,a,l.le,show dist (vertex x) p + dist p (vertex a) = _ by
        rw [between _ _ _ _ hp mid t]; ring⟩
    apply ih a _ (by omega)
    change dist (vertex a) p + dist p (vertex y) = _
    rw [between _ _ _ _ mid hp t]
    change dist (vertex x) p + dist p (vertex y) = _ at hp
    linarith

theorem movers (R : ℝ) : {x : Words | span 1 x ≤ R}.Finite := by
  have fin (n : ℕ) : {s : Tape | s.length ≤ n}.Finite := by
    induction n with
    | zero =>
      simp only [Nat.le_zero,List.length_eq_zero_iff]
      exact Set.finite_singleton _
    | succ n ih =>
      apply ((ih.prod (Set.finite_univ (α := Letter))).image
        (fun p => p.2 :: p.1) |>.insert []).subset
      rintro (_|⟨a,s⟩) h
      · exact Or.inl rfl
      exact Or.inr ⟨(s,a),⟨Nat.le_of_succ_le_succ h,Set.mem_univ _⟩,rfl⟩
  refine ((fin ⌈R/unit⌉₊).image mk).subset ?_
  intro x hx
  change ↑(steps 1 x) * unit ≤ R at hx
  have h := ((le_div_iff₀ unit_pos).mpr hx).trans (Nat.le_ceil (R/unit))
  rw [steps,inv_one,one_mul] at h
  exact ⟨x.toWord,show FreeGroup.norm x ≤ _ by exact_mod_cast h,mk_toWord⟩

end Engel.Cayley
