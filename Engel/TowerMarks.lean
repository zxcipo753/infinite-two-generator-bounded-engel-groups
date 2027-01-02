module

public import Engel.FillingTower

@[expose] public section

namespace Engel.FillingTower
open Subgroup NC
variable {u b : ℕ} {r : Size} {d : Scales} (C : FillingTower u b r d)

def project (i : ℕ) : ∀ n : ℕ, (C.stage i).Y.G →* (C.stage (i+n)).Y.G
  | 0 => MonoidHom.id _
  | n+1 => (C.arrow (i+n)).f.comp (project i n)

theorem project_marks (i n : ℕ) :
    (C.project i n).comp (C.stage i).mark = (C.stage (i+n)).mark := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [project,MonoidHom.comp_assoc,ih]
    exact C.marks (i+n)

theorem project_onto (i n : ℕ) : Function.Surjective (C.project i n) := by
  intro g
  obtain ⟨w,rfl⟩ := (C.stage (i+n)).onto g
  exact ⟨_,DFunLike.congr_fun (C.project_marks i n) w⟩

theorem project_embeds (i n : ℕ) (K : Subgroup (C.stage i).Y.G) (k : Finite K) :
    Set.InjOn (C.project i n) K := by
  induction n with
  | zero => exact fun _ _ _ _ h => h
  | succ n ih =>
    intro x hx y hy h
    have fin : Finite (K.map (C.project i n)) := ((Set.finite_coe_iff.mp k).image _).to_subtype
    rw [project,MonoidHom.comp_apply,MonoidHom.comp_apply] at h
    exact ih hx hy ((C.step (i+n)).embeds _ fin (mem_map_of_mem _ hx) (mem_map_of_mem _ hy) h)

/-- Lift all incidences of two marked subgroups at once. The two
subgroups need not together generate a finite group. -/
theorem project_lifts (i n : ℕ) (K H : Subgroup (C.stage i).Y.G) (k : Finite K) (h : Finite H)
    (q : (C.stage (i+n)).Y.G) :
    ∃ t : (C.stage i).Y.G, ∀ x ∈ K, ∀ y ∈ H,
      q*C.project i n x*q⁻¹ = C.project i n y → t*x*t⁻¹ = y := by
  induction n with
  | zero => exact ⟨q,fun _ _ _ _ e => e⟩
  | succ n ih =>
    have fk : Finite (K.map (C.project i n)) := ((Set.finite_coe_iff.mp k).image _).to_subtype
    have fh : Finite (H.map (C.project i n)) := ((Set.finite_coe_iff.mp h).image _).to_subtype
    obtain ⟨v,hv⟩ := C.two_marks (i+n) _ _ fk fh q
    obtain ⟨t,ht⟩ := ih v
    refine ⟨t,fun x hx y hy e => ht _ hx _ hy ?_⟩
    rw [project,MonoidHom.comp_apply,MonoidHom.comp_apply] at e
    exact hv _ (mem_map_of_mem _ hx) _ (mem_map_of_mem _ hy) e

theorem axial_ports (i) {v : (C.arrow i).cone.nodes}
    {K : Type} [Group K] [Finite K] {α : Cp r →* MulAut K}
    (m : (C.arrow i).cone.MatchAt v (axialMap r α)) (T : Set (AxialQ r α)) :
    Old (C.arrow i).f (m.j '' T) ↔ ∀ x ∈ T, x.right = 1 :=
  (C.local_ports i m T).trans (axial_designated r α T)

theorem pair_ports (i) {v : (C.arrow i).cone.nodes}
    {K : Type} [Group K] [Finite K] {α : Cp r →* MulAut K}
    (m : (C.arrow i).cone.MatchAt v (pairMap r α)) (T : Set (PairQ r α)) :
    Old (C.arrow i).f (m.j '' T) ↔ ∃ x, AxisGen r x ∧ ∀ a ∈ T, a.right ∈ zpowers x :=
  (C.local_ports i m T).trans (pair_designated r α T)

end Engel.FillingTower
