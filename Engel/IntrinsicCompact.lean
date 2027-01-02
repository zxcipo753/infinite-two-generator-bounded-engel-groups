module

public import Engel.ThickHull

@[expose] public section

namespace Engel.Cone
open Filter Topology Metric
variable {Y : Stage} [ProperSpace Y.X] {D r : ℝ} {S : Set Y.X}
    {F : Set (Set Y.X)} {h : ∀ C ∈ F, Strong D C} {W : pieces D F h}

omit [ProperSpace Y.X] in
theorem direction_le {x y : Direction W} {a : ℝ}
    (p : Travel W.val.carrier x.x y.x a) : dist x y ≤ a := by
  obtain ⟨_,⟨C,rfl⟩⟩ := W
  exact p.upper

theorem inward_direction (seg : Y.Segments) (ne : S.Nonempty) (car : W.val.carrier = collar S r)
    {s : ℝ} (hs : 0 ≤ s) (sr : s ≤ r) (x : Direction W) :
    ∃ y : Direction W, infDist y.x S ≤ r-s ∧ dist x y ≤ s := by
  have hx := x.mem
  rw [car] at hx
  obtain ⟨p,hp,w,b⟩ := inward seg ne hs sr hx
  have mem : p ∈ W.val.carrier := by rw [car]; exact (show infDist p S ≤ r-s from hp).trans (by linarith)
  refine ⟨⟨p,mem⟩,hp,(direction_le ?_).trans b⟩
  rwa [car]

theorem slack_segment (seg : Y.Segments) (car : W.val.carrier = collar S r)
    {s : ℝ} {x y : Direction W} (room : infDist x.x S ≤ r-s)
    (near : dist x.x y.x ≤ s) : dist x y ≤ s := by
  apply le_trans _ near
  apply direction_le
  apply Stage.segment_travel seg
  intro z hz
  rw [car]
  show infDist z S ≤ r
  have h : infDist z S ≤ infDist x.x S + dist z x.x := infDist_le_infDist_add_dist
  linarith [dist_nonneg (x := z) (y := y.x),dist_comm z x.x]

/-- Ambient compactness can be used even at the outer boundary of
a thickening. First move all directions inward by at most s. A limit
of these inward points still has slack s and lies within s of the
original limit, allowing a short intrinsic path back. -/
theorem compact_directions (seg : Y.Segments) (ne : S.Nonempty) (hr : 0 < r)
    (car : W.val.carrier = collar S r) {K : Set Y.X} (compact : IsCompact K) :
    IsCompact {x : Direction W | x.x ∈ K} := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro U hU
  let f := fun x : Direction W => x.x
  have hc : IsClosed W.val.carrier := by rw [car]; exact collar_closed _ _
  obtain ⟨p,⟨hp,pc⟩,lim⟩ := (compact.inter_right hc).ultrafilter_le_nhds (U.map f) (by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact mem_of_superset (le_principal_iff.mp hU) (fun x hx => ⟨hx,x.mem⟩))
  let z : Direction W := ⟨p,pc⟩
  have conv : Tendsto f (U : Filter (Direction W)) (𝓝 z.x) := lim
  refine ⟨z,hp,?_⟩
  change Tendsto id (U : Filter (Direction W)) (𝓝 z)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let s := min (ε/4) r
  have hs : 0 < s := lt_min (by linarith) hr
  have sr : s ≤ r := min_le_right _ _
  choose y depth bound using inward_direction seg ne car hs.le sr
  let g := fun x => (y x).x
  have near (x) : dist (f x) (g x) ≤ s :=
    (W.val.lower _ x.mem _ (y x).mem).trans (bound x)
  obtain ⟨w,⟨_,hw⟩,limw⟩ := ((isCompact_closedBall z.x (2*s)).inter_right
    (collar_closed S (r-s))).ultrafilter_le_nhds (U.map g) (by
      rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
      filter_upwards [Metric.tendsto_nhds.mp conv s hs] with x hx
      refine ⟨mem_closedBall.mpr ?_,depth x⟩
      linarith [dist_triangle (g x) (f x) z.x,dist_comm (g x) (f x),near x])
  have convw : Tendsto g (U : Filter (Direction W)) (𝓝 w) := limw
  have wz : dist z.x w ≤ s := le_of_tendsto (conv.dist convw) (Eventually.of_forall near)
  change infDist w S ≤ r-s at hw
  let v : Direction W := ⟨w,by rw [car]; exact hw.trans (by linarith)⟩
  have vz : dist v z ≤ s := slack_segment seg car hw ((dist_comm _ _).trans_le wz)
  filter_upwards [Metric.tendsto_nhds.mp convw s hs] with x hx
  have close : dist (y x) v ≤ s := slack_segment seg car (depth x) hx.le
  change dist x z < ε
  linarith [dist_triangle x (y x) z,dist_triangle (y x) v z,bound x,
    show s ≤ ε/4 from min_le_left _ _]

theorem compact_domain (seg : Y.Segments) (ne : S.Nonempty) (hr : 0 < r)
    (car : W.val.carrier = collar S r) (N : Subgroup Y.G) (o : Y.X) (B : ℝ)
    (reduce : ∀ x ∈ W.val.carrier, ∃ g ∈ N, g • x ∈ W.val.carrier ∧ dist (g • x) o ≤ B) :
    ∃ K : Set (Direction W), IsCompact K ∧
      ∀ x ∈ W.val.carrier, ∃ g ∈ N, ∃ y ∈ K, g • x = y.x := by
  refine ⟨_,compact_directions seg ne hr car (isCompact_closedBall o B),?_⟩
  intro x hx
  obtain ⟨g,hg,mem,close⟩ := reduce x hx
  exact ⟨g,hg,⟨_,mem⟩,mem_closedBall.mpr close,rfl⟩

end Engel.Cone
