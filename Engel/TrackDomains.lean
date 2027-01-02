module

public import Engel.TrackFamily

@[expose] public section

namespace Engel.Cayley
open FreeGroup

open Bounds Cone Metric Real
open scoped Pointwise
variable {Z : Stage} [MulAction Words Z.X] {u : ℕ} {i : Bool} {g : Words}

namespace Frame
variable (A : Frame Z u)

theorem domain (W : A.Index) : ∃ K : Set (Direction W), IsCompact K ∧
    ∀ x ∈ W.val.carrier, ∃ g ∈ A.kernel W, ∃ y ∈ K, g • x = y.x := by
  obtain ⟨i,g,e⟩ := carrier_mem A.strong W
  let D := arc (site i (blocks u) g 0) (site i (blocks u) g 1)
  have inc : D ⊆ track i (blocks u) g := track_arc (site_mem _ _ _ _) (site_mem _ _ _ _)
  let f : D → Direction W := fun t => ⟨A.φ t,by rw [e]; exact Set.mem_image_of_mem _ (inc t.2)⟩
  have short (p q : D) : dist (f p) (f q) ≤ dist p q := by
    refine le_trans (b := dist p.val q.val/(invEps u:ℝ)) (direction_le ?_)
      (div_le_self dist_nonneg (by linarith [width u]))
    rw [e]
    exact (track_travel (inc p.2) (inc q.2)).rescale A.φ (Layout.positive u) A.scale
  have cont : Continuous f := Metric.continuous_iff.mpr
    (fun x ε he => ⟨ε,he,fun y h => lt_of_le_of_lt (short y x) h⟩)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (arc_compact _ _)
  refine ⟨Set.range f,isCompact_range cont,fun x hx => ?_⟩
  rw [e] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨w,m,t⟩ := reduce_track hp
  refine ⟨w,?_,_,Set.mem_range_self (f := f) (⟨w • p,t⟩ : D),(A.equiv w p).symm⟩
  rw [A.member,e,A.moved,carrier,carrier,← track_image,m]

theorem fix_index {w : Words} {U : Set Z.X} (h : U ∈ A.sites) (m : (w • ·) '' U = U) :
    ∃ W : A.Index, w ∈ A.kernel W := by
  let W : A.Index := ⟨strongPiece U (A.strong U h),⟨U,h⟩,rfl⟩
  exact ⟨W,(A.member W w).mpr m⟩

theorem first_shift (i : Bool) (b : ℕ) : track i b (initial i b) = track i b 1 := by
  have eq := track_advance (i := i) (b := b) (g := 1) 1
  rw [one_mul,zpow_one] at eq
  exact eq

theorem shift_index (i : Bool) (w : Words) (t : track i (blocks u) w = track i (blocks u) 1) :
    ∃ W : A.Index, w ∈ A.kernel W := by
  apply A.fix_index (U := A.carrier i 1) ⟨i,1,rfl⟩
  rw [A.moved,mul_one,carrier,carrier,t]

theorem relations (i : Bool) : ∃ W : A.Index, initial i (blocks u) ∈ A.kernel W :=
  A.shift_index i _ (first_shift i (blocks u))

include A in
theorem family (rounding : sinh (10^35) ≤ (u:ℝ)) (seg : Z.Segments)
    (hyp : Hyperbolic Z.X (10^8/(invEps u:ℝ))) :
    ∃ C : Family tree (invEps u) (10^35), C.Small ∧
      (∀ j, ∃ W, initial j (blocks u) ∈ C.N W) ∧ ∀ W, C.E W = C.N W := by
  have hl := Layout.positive u
  have hd := (cancellation_margins u).1
  let C : Family tree (invEps u) (10^35) := {
    X := Z.X
    metric := Z.metric
    act := inferInstanceAs (MulAction Words Z.X)
    δ := 10^8/(invEps u:ℝ)
    positive := by positivity
    small := hd.trans (by gcongr; exact (by norm_num : (1000:ℝ) ≤ 10^3).trans (pow_le_pow_right₀ (by norm_num) (by decide)))
    radius := by norm_num
    factor := hl
    hyp := hyp
    seg := by
      intro x y s hs hi
      obtain ⟨z,_,a,b⟩ := seg x y s hs hi
      exact ⟨z,show dist x z + dist z y = dist x y by linarith,a,b⟩
    φ := A.φ
    onto := A.φ.surjective
    scale := A.scale
    equiv := A.equiv
    F := A.sites
    strong := A.strong
    inv := A.invariant
    N := A.kernel
    fix := fun W w => (A.member W w).mp
    move := A.floor rounding
    orbits := A.orbits
    compact := A.domain }
  refine ⟨C,⟨hd,A.closed,A.separate⟩,A.relations,fun W => ?_⟩
  ext w
  exact (C.mem_E W w).trans (A.member _ _).symm

end Frame
end Engel.Cayley
