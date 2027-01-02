module

public import Engel.TrackSeparation

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {g h : Words} {a c k : ℤ} {x y z p q : Point}

open Cone

theorem track_travel (l : x ∈ track i b g) (r : y ∈ track i b g) :
    Travel (track i b g) x y (dist x y) := by
  have := tree_geometry.proper
  exact Stage.segment_travel tree_segments x y _ (fun z hz => track_arc l r hz)

theorem track_strong (i : Bool) (b : ℕ) (g : Words) : Strong (10^8) (track i b g) := by
  refine ⟨⟨_,site_mem i b g 0⟩,fun _ l _ r => ⟨_,track_travel l r⟩,
    fun _ l _ r => (track_travel l r).upper.trans (by linarith),?_⟩
  intro x l y r z
  obtain ⟨v,h,d⟩ := Stage.project_to_chord tree_segments tree_geometry.hyperbolic x y z
  have m : v ∈ track i b g := track_arc l r h
  exact (Metric.infDist_le_dist_of_mem m).trans ((dist_comm _ _).le.trans d)

theorem site_shift (a k : ℤ) :
    (g * initial i b ^ k * g⁻¹) • site i b g a = site i b g (k+a) := by
  rw [site,site,vertex_mul,zpow_add]
  congr 1; group

theorem track_shift (k : ℤ) :
    ((g * initial i b ^ k * g⁻¹) • ·) '' track i b g = track i b g := by
  rw [track_image,inv_mul_cancel_right,track_advance]

theorem reduce_track (h : x ∈ track i b g) :
    ∃ w : Words, (w • ·) '' track i b g = track i b g ∧
      w • x ∈ arc (site i b g 0) (site i b g 1) := by
  obtain ⟨a,k⟩ := track_cell h
  refine ⟨_,track_shift (-a),?_⟩
  have l := arc_move (g * initial i b ^ (-a) * g⁻¹) k
  rw [site_shift,site_shift,neg_add_cancel,neg_add_cancel_left] at l
  exact l

theorem track_floor (pos : 0 < b) (fix : (h • ·) '' track i b g = track i b g)
    (ne : h ≠ 1) (x : Point) : period i b ≤ dist x (h • x) := by
  rw [track_image] at fix
  obtain ⟨z,hz⟩ := track_stabilizer pos fix
  have eq : h = g * initial i b ^ z * g⁻¹ := by rw [← hz,mul_inv_cancel_right]
  have nz : z ≠ 0 := by intro e; rw [e,zpow_zero,mul_one,mul_inv_cancel] at eq; exact ne eq
  have l : (1:ℝ) ≤ |(z:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |z| by have := abs_pos.mpr nz; omega)
  have st : tree.Stable (initial i b) (period i b) := by
    rw [← tape_value]; exact cyclic_stable (tape_cyclic _ _)
  have t : tree.Stable h (|(z:ℝ)| * period i b) :=
    Stage.stable_conjugate (st.zpow z) (isConj_iff.mpr ⟨g,eq.symm⟩)
  exact (le_mul_of_one_le_left (period_pos _ _).le l).trans (Stage.stable_le t x)

end Engel.Cayley
