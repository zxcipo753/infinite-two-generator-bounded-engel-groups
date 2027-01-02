module

public import Engel.ConeAction

@[expose] public section

namespace Engel.ConeAction
variable {Y Z : Stage} {f : Y.G →* Z.G} {L ρ b : ℝ} (A : ConeAction Y Z f L ρ)

theorem preferred (hb : 0 < b) (big : 1000*b ≤ ρ) {v : A.V}
    (ext : A.outside b (A.project v)) (a : Z.G) (ha : Z.disp a (A.project v) ≤ 10*b) :
    ∃ g : Y.G, f g = a ∧ dist v (g • v) = Z.disp a (A.project v) ∧
      ∀ h : Y.G, f h = a → dist v (h • v) ≤ 50*b → g = h := by
  obtain ⟨u,rfl⟩ := A.epi a
  obtain ⟨w,hw,he⟩ := A.neighborhood hb.le big ext ha
  obtain ⟨k,hk,e⟩ := A.fibers (u • v) w ((A.equiv _ _).trans hw.symm)
  let g := k*u
  have proj : f g = f u := by unfold g; rw [map_mul,hk,one_mul]
  have d : dist v (g • v) = Z.disp (f u) (A.project v) := by
    unfold g; rw [mul_smul,e]; exact he
  refine ⟨g,proj,d,fun h eq bound => ?_⟩
  by_contra hn
  have p := A.outside_gap hb.le big ext (g⁻¹*h) (by rw [map_mul,map_inv,eq,proj,inv_mul_cancel])
    (fun a => hn (inv_mul_eq_one.mp a))
  rw [← A.iso g,← mul_smul,mul_inv_cancel_left] at p
  linarith [dist_triangle (g • v) v (h • v),dist_comm v (g • v)]

theorem product_lift (hb : 0 < b) (big : 1000*b ≤ ρ) {v : A.V}
    (ext : A.outside b (A.project v)) (g h : Y.G)
    (small : dist v (g • v) + dist v (h • v) ≤ 50*b)
    (short : Z.disp (f g*f h) (A.project v) ≤ 10*b) :
    dist v ((g*h) • v) = Z.disp (f g*f h) (A.project v) := by
  obtain ⟨u,_,eq,unique⟩ := A.preferred hb big ext _ short
  have e := unique (g*h) (map_mul _ _ _) (by
    rw [mul_smul]
    linarith [dist_triangle v (g • v) (g • h • v),A.iso g v (h • v)])
  rwa [← e]

/-- A continuous lifted path has connected image. At each point
displacement upstairs is either at most 10b or greater than 50b. -/
theorem connected_lift (hb : 0 < b) (big : 1000*b ≤ ρ) {S : Set A.V}
    (conn : IsPreconnected S) (ext : ∀ v ∈ S, A.outside b (A.project v))
    (a : Z.G) (small : ∀ v ∈ S, Z.disp a (A.project v) ≤ 10*b)
    {v : A.V} (hv : v ∈ S) :
    ∃ g : Y.G, f g = a ∧ ∀ w ∈ S, dist w (g • w) = Z.disp a (A.project w) := by
  obtain ⟨g,fg,d,_⟩ := A.preferred hb big (ext v hv) a (small v hv)
  let u := fun w : A.V => dist w (g • w)
  have cont : Continuous u := continuous_id.dist (Isometry.of_dist_eq (A.iso g)).continuous
  have good (w) (hw : w ∈ S) (h : u w ≤ 50*b) : u w = Z.disp a (A.project w) := by
    obtain ⟨t,_,e,uniq⟩ := A.preferred hb big (ext w hw) a (small w hw)
    rwa [uniq g fg h] at e
  refine ⟨g,fg,fun w hw => good w hw ?_⟩
  by_contra! far
  have l : u v ≤ 10*b := d.trans_le (small _ hv)
  obtain ⟨z,hz,e⟩ := conn.intermediate_value hv hw cont.continuousOn
    (show 20*b ∈ Set.Icc (u v) (u w) from ⟨by linarith,by linarith⟩)
  linarith [good z hz (by linarith),small z hz]

end Engel.ConeAction
