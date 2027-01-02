module

public import Engel.OrbitMetric
public import Engel.Action

@[expose] public section

namespace Engel.Cone.Orbit
open Function

variable {X G H : Type} [Group G] [Group H] [MulAction G X]
    {f : G →* H} (onto : Surjective f)

noncomputable def move (onto : Surjective f) (h : H) (v : Space f.ker X) : Space f.ker X :=
  proj f.ker (surjInv onto h • v.out)

theorem move_proj (g : G) (x : X) : move onto (f g) (proj f.ker x) = proj f.ker (g • x) := by
  let a := surjInv onto (f g)
  have ha : f a = f g := surjInv_eq onto _
  obtain ⟨k,hk⟩ := (eq (J := f.ker) _ _).mp (out (proj f.ker x))
  have h : a*k.val*g⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,ha,show f k.val = 1 from k.property]
    group
  unfold move
  apply (eq _ _).mpr
  refine ⟨⟨_,h⟩,?_⟩
  change (a*k.val*g⁻¹) • (g • x) = a • _
  rw [mul_smul,inv_smul_smul,mul_smul]
  exact congrArg (a • ·) hk

@[instance_reducible]
noncomputable def action (onto : Surjective f) : MulAction H (Space f.ker X) where
  smul := move onto
  one_smul v := by
    change move onto 1 v = v
    obtain ⟨x,rfl⟩ := Quotient.exists_rep v
    change move onto 1 (proj f.ker x) = proj f.ker x
    rw [← map_one f,move_proj,one_smul]
  mul_smul g h v := by
    obtain ⟨a,rfl⟩ := onto g
    obtain ⟨b,rfl⟩ := onto h
    obtain ⟨x,rfl⟩ := Quotient.exists_rep v
    change move onto (f a * f b) (proj f.ker x) = move onto _ (move onto _ (proj f.ker x))
    rw [← map_mul,move_proj,move_proj,move_proj,mul_smul]

variable [MetricSpace X]
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)

include iso in
theorem move_le (g : G) (x y : X) :
    distance (proj f.ker (g • x)) (proj f.ker (g • y)) ≤ distance (proj f.ker x) (proj f.ker y) := by
  have e (k : f.ker) (u v : X) : dist (k • u) (k • v) = dist u v := iso k.val _ _
  apply (lower e _ _ _).mpr
  intro j
  have hk : g*j.val*g⁻¹ ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,show f j.val = 1 from j.property]
    group
  have h := (lower e (g • x) (g • y) _).mp le_rfl ⟨_,hk⟩
  change distance _ _ ≤ dist (g • x) ((g*j.val*g⁻¹) • (g • y)) at h
  rwa [mul_smul,inv_smul_smul,mul_smul,iso] at h

include iso in
theorem move_iso (h : H) (u v : Space f.ker X) :
    distance (move onto h u) (move onto h v) = distance u v := by
  obtain ⟨g,rfl⟩ := onto h
  obtain ⟨x,rfl⟩ := Quotient.exists_rep u
  obtain ⟨y,rfl⟩ := Quotient.exists_rep v
  change distance (move onto _ (proj f.ker x)) (move onto _ (proj f.ker y)) = _
  rw [move_proj,move_proj]
  exact le_antisymm (move_le iso _ _ _) (by
    have t := move_le (f := f) iso g⁻¹ (g • x) (g • y)
    rw [inv_smul_smul,inv_smul_smul] at t
    exact t)

noncomputable def stage (onto : Surjective f)
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)
    (gap : DiscreteMoves f.ker X) (x : X) : Stage where
  G := H
  grp := inferInstance
  X := Space f.ker X
  metric := metric (fun j => iso j.val) gap
  act := action onto
  iso := move_iso onto iso
  base := proj f.ker x

end Engel.Cone.Orbit
