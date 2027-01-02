module

public import Engel.ShortCones

@[expose] public section

namespace Engel.Cone.Family
open Metric Real
variable {Y : Stage} {L R : ℝ} (P : Family Y L R)

theorem walk_cut (x y : P.upstairs.X) (s ε : ℝ)
    (lo : 0 ≤ s) (hi : s ≤ dist x y) (pos : 0 < ε) :
    ∃ z, dist x z ≤ s ∧ dist z y ≤ dist x y-s+ε := by
  have e : glued (S := pieces P.δ P.F P.strong) (ρ := R) x y < dist x y+ε/2 :=
    show dist x y < _ by linarith
  obtain ⟨a,w,ha⟩ := exists_lt_of_csInf_lt
    (connected P.radius (pieces_laws P.strong) (pieces_nonempty P.strong) x y) e
  change Walk (S := pieces P.δ P.F P.strong) (ρ := R) x y a at w
  have f : dist x y ≤ a := w.upper P.radius
  obtain ⟨v,d,t⟩ := w.cut P.radius P.seg lo (hi.trans f) (show 0 < ε/2 by linarith)
  exact ⟨v,d,t.trans (by linarith)⟩

theorem upstairs_bound (h : P.Small) : Hyperbolic P.upstairs.X (10^5) := by
  have u : (1:ℝ)/10^1000 ≤ 0.000001 :=
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10^6)
      (pow_le_pow_right₀ (by norm_num) (by decide : 6 ≤ 1000))).trans (by norm_num)
  let A : Atlas P.X P.upstairs.X P.Index P.δ R := {
    tiny := ⟨P.positive,h.1.trans u⟩
    radius := P.radius
    hyp := P.hyp
    seg := P.seg
    cut := P.walk_cut
    C := fun i => i.val.carrier
    qc := by
      intro i x hx y hy z
      obtain ⟨w,hw,k⟩ := i.val.qc _ hx _ hy z P.δ P.positive
      exact ⟨w,hw,by linarith [P.positive]⟩
    separate := by
      intro i j x y H a
      by_contra ne
      have ine : i.val.carrier ≠ j.val.carrier := fun e => ne (piece_ext P.strong e)
      have near (k : P.Index) (hk : k ∈ ({i,j} : Set P.Index)) (z : P.X)
          (hz : z ∈ ({x,y} : Set P.X)) : infDist z k.val.carrier ≤ 5*P.δ := by
        obtain ⟨w,hw,d⟩ := H k hk z hz
        exact (infDist_le_dist_of_mem hw).trans d
      have b := h.2.2 _ (carrier_mem P.strong i) _ (carrier_mem P.strong j) ine x y
        (near i (by simp) x (by simp)) (near j (by simp) x (by simp))
        (near i (by simp) y (by simp)) (near j (by simp) y (by simp))
      exact (not_le.mpr a) (b.trans (u.trans (by norm_num)))
    base := P.rimPoint
    lip := base_short P.radius P.strong
    sh := P.shadow
    foot := P.portal
    mem := P.portal_mem
    gate := fun i p => (P.gate_exists i (P.shadow p)).choose_spec.2.2
    top := P.level
    top_bd := P.level_top
    own := fun _ _ k => P.portal_eq k
    unique := P.level_unique
    ray := P.lamp
    rim := P.lamp_rim
    radial := fun i p s t a b c d =>
      radial_upper P.radius (P.lamp_coord i p s a b) (P.lamp_coord i p t c d)
    cover := by
      intro p
      rcases (P.shadow_exists p).choose_spec with e|⟨i,k,_⟩
      · exact Or.inl e
      exact Or.inr ⟨i,k,P.lamp_inside k⟩
    meet := P.fork
    symm := P.fork_symm
    bounds := P.fork_bounds
    link := P.fork_link
    join := P.junction
    nearby := P.near_fork
    short := P.near_pair }
  exact A.global_bound

end Engel.Cone.Family

theorem Engel.Cone.small_upstairs : Engel.Cone.SmallUpstairs :=
  fun _ _ C _ h => C.upstairs_bound h
