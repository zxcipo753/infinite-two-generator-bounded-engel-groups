module

public import Engel.CriticalImage

@[expose] public section

namespace Engel.Local
variable {𝕜 : Type} [Field 𝕜] {L : Type} [LieRing L] [LieAlgebra 𝕜 L]

variable {p : ℕ}

namespace Critical
variable {a : Bool → L} (h : Critical 𝕜 p a)
include h

theorem nontrivial : Nontrivial L := by
  obtain ⟨v,_,e⟩ := Set.not_subset.mp (h.alive 0)
  exact ⟨v,0,fun t => e ((LieSubmodule.mem_bot _).mpr t)⟩

theorem centerless (v : L) (c : ∀ y : L, ⁅y,v⁆ = 0) : v = 0 := by
  by_contra ne
  obtain ⟨n,le⟩ := h.large (LieAlgebra.center 𝕜 L) ⟨v,c,ne⟩
  apply h.alive (n+1)
  rintro _ ⟨x,hx,i,rfl⟩
  rw [← lie_skew,(show ∀ y : L, ⁅y,x⁆ = 0 from le hx) (a i),neg_zero]
  exact zero_mem _

theorem detects (N : LieIdeal 𝕜 L) {s} (mem : s ∈ N) (ne : s ≠ (0 : L)) :
    ∃ S : Set L, S.Finite ∧ S ⊆ N ∧ ∀ v : L, (∀ x ∈ S, ⁅x,v⁆ = 0) → v = 0 := by
  by_contra bad
  have active : Active N := by
    intro S hs le
    by_contra fail
    exact bad ⟨S,hs,le,fun v hv => by by_contra b; exact fail ⟨v,b,hv⟩⟩
  obtain ⟨M,i,max⟩ := maximal_active active
  obtain ⟨n,t⟩ := h.large M ⟨s,i mem,ne⟩
  have top := top_of_active h.gen h.nil max t
  obtain ⟨v,nz,hv⟩ := max.1 _ (Set.finite_range a) (fun x _ => top x)
  apply nz
  apply h.centerless
  have e := commute_all h.gen (N := ⊥) (x := v) (fun j =>
    (LieSubmodule.mem_bot _).mpr (hv _ ⟨j,rfl⟩))
  exact fun y => (LieSubmodule.mem_bot _).mp (e y)

end Critical
end Engel.Local
