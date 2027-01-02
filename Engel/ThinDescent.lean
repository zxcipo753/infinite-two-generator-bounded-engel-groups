module

public import Engel.ThinPenultimate

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

namespace Top
variable (h : Top D d)
include h

theorem preserves {m : ℕ} (eq : d = m+2) {u v : L}
    (hu : u ∈ level D (m+1)) (hv : v ∈ level D 2) : ⁅u,v⁆ ∈ level D 2 := by
  obtain ⟨b,rfl⟩ := hv
  have hz := lower eq hu
  have t := h.first hz b
  have e : D (D ⁅u,b⁆) = ⁅D u,D b⁆ + (⁅D u,D b⁆ + ⁅u,D (D b)⁆) := by
    rw [h.deriv,map_add,h.deriv,h.last hz,zero_lie,zero_add,h.deriv]
  have s : D (D ⁅u,b⁆) ∈ level D 2 := ⟨_,rfl⟩
  rw [e] at s
  have r := sub_mem (sub_mem s t) t
  simp only [add_sub_cancel_left] at r
  exact r

theorem second {m : ℕ} (eq : d = m+2) {u : L} (hu : u ∈ level D (m+1)) (v : L) :
    ⁅D u,⁅D u,v⁆⁆ ∈ level D 2 := by
  have hz := lower eq hu
  have t := h.first hz ⁅u,v⁆
  rw [h.deriv,lie_add,leibniz_lie (D u) u,h.self eq hu,zero_lie,zero_add] at t
  simpa only [add_sub_cancel_right] using sub_mem t (h.preserves eq hu (h.first hz v))

theorem climb {m : ℕ} (eq : d = m+2) {u : L} (hu : u ∈ level D (m+1))
    (v : L) (j : ℕ) : (fun w => ⁅D u,w⁆)^[j+2] v ∈ level D (j+2) := by
  induction j with
  | zero => exact h.second eq hu v
  | succ j ih =>
    rw [show j+1+2 = j+2+1 by omega,Function.iterate_succ_apply']
    exact h.rise (lower eq hu) (by omega) ih

theorem kill {m : ℕ} (eq : d = m+2) {u v : L}
    (hu : u ∈ level D (m+1)) (hv : v ∈ level D m) :
    ⁅D u,⁅D u,v⁆⁆ = 0 := by
  have r := h.rise (lower eq hu) (by have := h.large; omega) hv
  rw [h.symmetry eq hu r,h.deriv,h.last (lower eq hu),zero_lie,zero_add]
  have dv : D v ∈ level D (m+1) := by
    obtain ⟨a,rfl⟩ := hv
    exact ⟨a,by rw [pow_succ',Module.End.mul_apply]⟩
  rw [h.symmetry eq hu dv]
  exact h.twice eq hu dv

theorem descent (big : 5 < p) (a b : L) :
    (fun w => ⁅(D^d) a,w⁆)^[d] b = 0 := by
  have size := h.large
  obtain ⟨m,eq⟩ : ∃ m, d = m+2 := ⟨d-2,by omega⟩
  let u := (D^(m+1)) a
  have hu : u ∈ level D (m+1) := ⟨a,rfl⟩
  have e : (D^d) a = D u := by rw [eq,pow_succ',Module.End.mul_apply]
  rw [e,eq]
  by_cases l : 2 ≤ m
  · obtain ⟨j,hj⟩ : ∃ j, m = j+2 := ⟨m-2,by omega⟩
    have t := h.climb eq hu b j
    rw [← hj] at t
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact h.kill eq hu t
  have low : m = 1 := by omega
  have hv : ⁅D u,⁅D u,b⁆⁆ ∈ level D (m+1) := by rw [low]; exact h.second eq hu b
  obtain ⟨v,hv'⟩ := hv
  have t := h.relation m eq a v
  have s := h.symmetry eq hu (show (D^(m+1)) v ∈ level D (m+1) from ⟨v,rfl⟩)
  change (2:ℕ) • ⁅D u,_⁆ + d • ⁅u,_⁆ = 0 at t
  rw [← s,← add_smul,hv'] at t
  rw [show m+2 = 3 by omega]
  exact natural_cancel (p := p) (by omega) (by omega) t

end Top
end Engel.Thin
