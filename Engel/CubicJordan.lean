module

public import Engel.CubicImage

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

namespace Cube
variable (h : Cube D)

noncomputable def pre (v : level D 2) : L := Classical.choose v.property

theorem pre_eq (v : level D 2) : D (D (pre v)) = v.val := Classical.choose_spec v.property

noncomputable def act (a : level D 2) : Module.End (ZMod p) (level D 2) where
  toFun b := ⟨⁅D (pre a),b.val⁆,h.stable _ b.property⟩
  map_add' _ _ := Subtype.ext (lie_add _ _ _)
  map_smul' _ _ := Subtype.ext (lie_smul _ _ _)

theorem symm (a b : level D 2) : h.act a b = h.act b a := by
  apply Subtype.ext
  change ⁅D (pre a),b.val⁆ = ⁅D (pre b),a.val⁆
  simpa only [pre_eq] using h.symmetry (pre a) (pre b)

theorem act_eq {a : level D 2} {x : L} (e : D (D x) = a.val) (b : level D 2) :
    (h.act a b).val = ⁅D x,b.val⁆ := by
  rw [h.symm]
  change ⁅D (pre b),a.val⁆ = ⁅D x,b.val⁆
  rw [← e,h.symmetry,pre_eq]

theorem act_square (a : level D 2) :
    D (D ⁅pre a,D (pre a)⁆) = (h.act a a).val := by
  rw [h.product,pre_eq]
  rfl

noncomputable def algebra : Quadratic.Jordan p (level D 2) where
  M :=
    { toFun := h.act
      map_add' x y := by
        apply LinearMap.ext
        intro a
        rw [LinearMap.add_apply,h.symm,map_add,h.symm a x,h.symm a y]
      map_smul' t x := by
        apply LinearMap.ext
        intro a
        rw [h.symm,map_smul,h.symm a x]
        rfl }
  symm := h.symm
  identity a := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change (h.act a (h.act (h.act a a) v)).val = (h.act (h.act a a) (h.act a v)).val
    rw [h.act_eq (pre_eq a),h.act_eq (h.act_square a),h.act_eq (h.act_square a),
      h.act_eq (pre_eq a)]
    exact h.jordan _ v.property

theorem U_eq (a : level D 2) (v : level D 2) :
    (h.algebra.U a v).val = ⁅D (pre a),⁅D (pre a),v.val⁆⁆ +
      ⁅D (pre a),⁅D (pre a),v.val⁆⁆ - ⁅D ⁅pre a,D (pre a)⁆,v.val⁆ := by
  change (h.act a (h.act a v)).val + (h.act a (h.act a v)).val -
    (h.act (h.act a a) v).val = _
  rw [h.act_eq (h.act_square a)]
  rfl

theorem jordan_power (a : level D 2) (n : ℕ) :
    (h.algebra.power a n).val = (fun v => ⁅D (pre a),v⁆)^[n] a.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',← ih]
    rfl

end Cube
end Engel.Thin
