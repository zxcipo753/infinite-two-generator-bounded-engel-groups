module

public import Engel.PolarSegment
public import Engel.ConeCompact

@[expose] public section

namespace Engel.Cone
open Real
variable {X : Type} [MetricSpace X] {D ρ r t a s : ℝ}
    {F : Set (Set X)} {h : ∀ C ∈ F, Strong D C}
    {W : pieces D F h} {p q : Point (pieces D F h) ρ} {x y : X}

theorem travel_cut {C : Set X} (w : Travel C x y a) (lo : 0 ≤ s) (hi : s ≤ a) :
    ∃ z ∈ C, intrinsic C x z ≤ s ∧ intrinsic C z y ≤ a-s := by
  obtain ⟨_,f,rfl,rfl,hc,hf⟩ := w
  refine ⟨f s,hc s lo hi,Travel.upper ⟨lo,f,rfl,rfl,fun u hu hu' =>
    hc u hu (hu'.trans hi),fun u v hu huv hv => hf u v hu huv (hv.trans hi)⟩,?_⟩
  refine Travel.upper ⟨sub_nonneg.mpr hi,fun u => f (s+u),by simp,by simp,?_,?_⟩
  · intro u hu hu'
    exact hc _ (by linarith) (by linarith)
  intro u v hu huv hv
  simpa using hf (s+u) (s+v) (by linarith) (by linarith) (by linarith)

theorem length_cut (path : Travel W.val.carrier x y a) (lo : 0 ≤ s) (hi : s ≤ a) :
    ∃ z ∈ W.val.carrier, W.val.length x z ≤ s ∧ W.val.length z y ≤ a-s := by
  obtain ⟨_,⟨C,rfl⟩⟩ := W
  exact travel_cut path lo hi

theorem longer_arc (hr : 1 ≤ ρ) (i : Coord W x r p) (j : Coord W y t q)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a, Travel W.val.carrier x y a ∧ stepCost ρ W x r y t ≤ polar r t (angle ρ a) ∧
      polar r t (angle ρ a) < stepCost ρ W x r y t + ε := by
  obtain ⟨hx,rp,_⟩ := i.bounds hr
  obtain ⟨hy,tp,_⟩ := j.bounds hr
  have e : W.val.length x y = intrinsic W.val.carrier x y := by
    obtain ⟨_,⟨C,rfl⟩⟩ := W
    rfl
  have c : Continuous (fun u => polar r t (angle ρ u)) := by
    apply continuousOn_arcosh.comp_continuous
    · unfold angle
      fun_prop
    exact fun u => polar_arg rp tp _
  obtain ⟨δ,hδ,close⟩ := Metric.continuous_iff.mp c (W.val.length x y) ε he
  have nonempty : ∃ a, Travel W.val.carrier x y a :=
    (h _ (carrier_mem h W)).paths _ hx _ hy
  obtain ⟨a,pa,ha⟩ := exists_lt_of_csInf_lt nonempty
    (show intrinsic W.val.carrier x y < W.val.length x y + δ by linarith)
  have l : W.val.length x y ≤ a := e.trans_le (Travel.upper pa)
  have hd := close a (by rw [Real.dist_eq,abs_of_nonneg (by linarith : 0 ≤ a-W.val.length x y)]
                         linarith)
  rw [Real.dist_eq,abs_lt] at hd
  refine ⟨a,pa,polar_mono rp tp (angle_nonneg hr (dist_nonneg.trans
    (W.val.lower _ hx _ hy))) (min_le_left _ _) ?_,?_⟩
  · exact min_le_min_left _ (div_le_div_of_nonneg_right l
      (sinh_nonneg_iff.mpr (by linarith)))
  unfold stepCost
  linarith

theorem cut_capped (hr : 1 ≤ ρ) (i : Coord W x r p) (j : Coord W y t q)
    (lo : 0 ≤ s) (hi : s ≤ polar r t π) :
    ∃ w, glued p w ≤ s ∧ glued w q ≤ polar r t π - s := by
  obtain ⟨hx,rp,rt⟩ := i.bounds hr
  obtain ⟨hy,tp,tt⟩ := j.bounds hr
  have d : polar r t π = r+t := by
    rw [polar,cos_pi,mul_neg_one,sub_neg_eq_add,← cosh_add,arcosh_cosh (by linarith)]
  have e := j.from_apex hr (pieces_laws h) (pieces_nonempty h)
  have f := i.from_apex hr (pieces_laws h) (pieces_nonempty h)
  rw [glued_symm hr (pieces_laws h)] at f
  rw [d] at hi ⊢
  rcases le_total s r with a|a
  · obtain ⟨w,k⟩ := point_at ρ hx (sub_nonneg.mpr a) (by linarith)
    refine ⟨w,(radial_upper hr i k).trans (by rw [sub_sub_cancel,abs_of_nonneg lo]),?_⟩
    have m := k.from_apex hr (pieces_laws h) (pieces_nonempty h)
    rw [glued_symm hr (pieces_laws h)] at m
    apply (glued_triangle hr (pieces_laws h) (pieces_nonempty h) w (.apex W) q).trans
    linarith
  obtain ⟨w,k⟩ := point_at ρ hy (sub_nonneg.mpr a) (by linarith)
  refine ⟨w,?_,(radial_upper hr k j).trans (by
    rw [abs_of_nonpos (show s-r-t ≤ 0 by linarith)]; linarith)⟩
  apply (glued_triangle hr (pieces_laws h) (pieces_nonempty h) p (.apex W) w).trans
  linarith [k.from_apex hr (pieces_laws h) (pieces_nonempty h)]

theorem cut_arc (hr : 1 ≤ ρ) (i : Coord W x r p) (j : Coord W y t q)
    (lo : 0 ≤ s) (hi : s ≤ stepCost ρ W x r y t) {ε : ℝ} (he : 0 < ε) :
    ∃ w, glued p w ≤ s ∧ glued w q ≤ stepCost ρ W x r y t - s + ε := by
  obtain ⟨a,pa,low,high⟩ := longer_arc hr i j he
  suffices ex : ∃ w, glued p w ≤ s ∧ glued w q ≤ polar r t (angle ρ a) - s by
    obtain ⟨w,b,c⟩ := ex
    exact ⟨w,b,by linarith⟩
  have ha : 0 ≤ a := pa.1
  have hs := sinh_pos_iff.mpr (show 0 < ρ by linarith)
  obtain ⟨hx,rp,rt⟩ := i.bounds hr
  obtain ⟨hy,tp,tt⟩ := j.bounds hr
  have le := hi.trans low
  unfold angle at le ⊢
  rcases le_total π (a/sinh ρ) with hc|hc
  · rw [min_eq_left hc] at le ⊢
    exact cut_capped hr i j lo le
  rw [min_eq_right hc] at le ⊢
  obtain ⟨u,α,up,ut,ap,ahi,e,f⟩ := polar_interpolate rp tp rt tt
    (div_nonneg ha hs.le) hc lo le
  obtain ⟨z,hz,left,right⟩ := length_cut pa (mul_nonneg ap hs.le) ((le_div_iff₀ hs).mp ahi)
  obtain ⟨w,k⟩ := point_at ρ hz up ut
  have l := (Walk.arc .start i k).upper hr
  have b := (Walk.arc .start k j).upper hr
  rw [zero_add,stepCost] at l b
  refine ⟨w,l.trans ((polar_mono rp up (angle_nonneg hr (dist_nonneg.trans
    (W.val.lower _ hx _ hz))) (ahi.trans hc) ?_).trans_eq e),
    b.trans ((polar_mono up tp (angle_nonneg hr (dist_nonneg.trans
    (W.val.lower _ hz _ hy))) (by linarith) ?_).trans_eq f)⟩
  · exact min_le_of_right_le ((div_le_iff₀ hs).mpr left)
  apply min_le_of_right_le
  rw [div_le_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
  exact right

end Engel.Cone
