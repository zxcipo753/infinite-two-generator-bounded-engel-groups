module

public import Engel.ThinExpansion

@[expose] public section

namespace Engel.Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]
  {D : Module.End (ZMod p) L} {d : ℕ}

namespace Top
variable (h : Top D d)

theorem lower {m : ℕ} (eq : d = m+2) {u : L} (hu : u ∈ level D (m+1)) :
    D u ∈ level D d := by
  obtain ⟨a,rfl⟩ := hu
  exact ⟨a,by rw [eq,pow_succ',Module.End.mul_apply]⟩

include h

theorem symmetry {m : ℕ} (eq : d = m+2) {u v : L}
    (hu : u ∈ level D (m+1)) (hv : v ∈ level D (m+1)) :
    ⁅D u,v⁆ = ⁅u,D v⁆ := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  have t := h.relation m eq a b
  have s := h.relation m eq b a
  rw [← lie_skew (D _) _,← lie_skew ((D^(m+1)) b) _,smul_neg,smul_neg,← neg_add,
    neg_eq_zero] at s
  have size := h.large
  have lt := h.small
  have aux (x y : L) (e : (2:ℕ) • x + d • y = 0) (f : (2:ℕ) • y + d • x = 0) :
      x = y := by
    apply sub_eq_zero.mp
    apply natural_cancel (n := m) (p := p) (by omega) (by omega)
    rw [eq,add_smul] at e f
    calc
      _ = (2 • y + (m • x + 2 • x)) - (2 • x + (m • y + 2 • y)) := by
        rw [smul_sub]; abel
      _ = _ := by rw [e,f,sub_self]
  exact aux _ _ t s

theorem self {m : ℕ} (eq : d = m+2) {u : L} (hu : u ∈ level D (m+1)) :
    ⁅D u,u⁆ = 0 := by
  have lt := h.small
  have size := h.large
  apply natural_cancel (n := 2) (p := p) (by decide) (by omega)
  rw [two_nsmul,h.symmetry eq hu hu,← lie_skew u (D u)]
  exact (congrArg (fun t => -⁅D u,u⁆ + t)
    ((congrArg Neg.neg (h.symmetry eq hu hu)).trans (lie_skew _ _))).trans (neg_add_cancel _)

theorem closed {m : ℕ} (eq : d = m+2) {u v : L}
    (hu : u ∈ level D (m+1)) (hv : v ∈ level D (m+1)) : ⁅u,v⁆ ∈ level D (m+1) := by
  obtain ⟨a,rfl⟩ := hu
  have du := lower eq hv
  have size := h.large
  have t := h.pair a v (h.last du) m
  have z : ⁅(D^m) a,D v⁆ ∈ level D (m+1) := by
    rw [← lie_skew]
    exact neg_mem (h.rise du (show 0 < m by omega) ⟨a,rfl⟩)
  rw [eq_sub_of_add_eq t.symm]
  exact sub_mem (show (D^(m+1)) ⁅a,v⁆ ∈ level D (m+1) from ⟨_,rfl⟩)
    ((level D _).toAddSubgroup.nsmul_mem z _)

theorem twice {m : ℕ} (eq : d = m+2) {u v : L}
    (hu : u ∈ level D (m+1)) (hv : v ∈ level D (m+1)) :
    ⁅u,⁅u,D v⁆⁆ = 0 := by
  have t := h.symmetry eq hu (h.closed eq hu hv)
  rw [leibniz_lie,h.self eq hu,zero_lie,zero_add,h.deriv,h.symmetry eq hu hv,lie_add] at t
  exact (add_left_cancel (t.symm.trans (add_zero _).symm))

end Top
end Engel.Thin
