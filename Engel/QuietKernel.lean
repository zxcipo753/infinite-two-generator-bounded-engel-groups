module

public import Engel.WindowTurns

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D R ρ o h u v t w s d L : ℝ}
    {T U : Bool → Y.X}

open Metric Subgroup
variable {K H E : Subgroup Y.G} {x y : Y.X} {g : Y.G}

theorem finiteExtension.core_disp (ext : Y.finiteExtension H E)
    (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (fin : Finite K) (norm : H ≤ normalizer (K : Set Y.G)) (hg : g ∈ K)
    (p : Y.X) (hp : p ∈ Y.LineCore (Y.orbitSet E Y.base)) : Y.disp g p ≤ 16*D := by
  obtain ⟨z,hz⟩ := finite_center seg hyp K fin
  obtain ⟨b,⟨k,hk,rfl⟩,_,ang⟩ := away_from_core hyp hd.le (ext.core z hp) z 0
  have low : gp z (k • z) p ≤ 3*D := by
    linarith [gp_side (k • z) z p,gp_comm p (k • z) z,gp_comm z (k • z) p]
  have bound : Y.disp g (k • z) ≤ 4*D := by
    have q := hz _ ((mem_normalizer_iff''.mp (norm hk) g).mp hg)
    rw [disp,mul_smul,mul_smul,← Y.iso k z,smul_inv_smul] at q
    exact q
  obtain ⟨w,bt,near⟩ := project_to_chord seg hyp z (k • z) p
  linarith [segment_disp hyp (hz g hg) bound bt,disp_base_change g p w,dist_comm p w]

theorem near_core {S : Set Y.X} (ne : S.Nonempty) (hd : 0 < D)
    (near : infDist x {z | infDist z S ≤ 10000*D} ≤ 5*D) :
    ∃ z ∈ S, dist x z ≤ 10010*D := by
  have n : {z | infDist z S ≤ 10000*D}.Nonempty := by
    obtain ⟨v,hv⟩ := ne
    exact ⟨v,show infDist v S ≤ _ by rw [infDist_zero_of_mem hv]; linarith⟩
  obtain ⟨u,hu,du⟩ := (infDist_lt_iff n).mp (near.trans_lt (show 5*D < 6*D by linarith))
  change infDist u S ≤ _ at hu
  obtain ⟨z,hz,dz⟩ := (infDist_lt_iff ne).mp (hu.trans_lt (show 10000*D < 10001*D by linarith))
  exact ⟨z,hz,by linarith [dist_triangle x u z]⟩

theorem finiteExtension.quiet (ext : Y.finiteExtension H E)
    (seg : Y.Segments) (S : Y.Scan γ (dist x y) D R ρ) (hd : 0 < D)
    (fin : Finite K) (norm : H ≤ normalizer (K : Set Y.G))
    (ne : (Y.LineCore (Y.orbitSet E Y.base)).Nonempty)
    (l : γ 0 = x) (r : γ (dist x y) = y)
    (a : infDist x (Y.orbitHull D E) ≤ 5*D) (b : infDist y (Y.orbitHull D E) ≤ 5*D)
    (hg : g ∈ K) : Y.Quiet γ (dist x y) R g := by
  have bd (p : Y.X) (hp : infDist p (Y.orbitHull D E) ≤ 5*D) : Y.disp g p ≤ 21000*D := by
    obtain ⟨z,hz,d⟩ := near_core ne hd hp
    linarith [ext.core_disp seg S.hyp hd fin norm hg z hz,disp_base_change g p z]
  intro t ht
  have bt : dist x (γ t) + dist (γ t) y = dist x y := by
    have j := S.ruler.spacing (show On (dist x y) 0 from ⟨le_rfl,dist_nonneg⟩) ht
    have k := S.ruler.spacing ht (show On (dist x y) (dist x y) from ⟨dist_nonneg,le_rfl⟩)
    rw [l,abs_of_nonpos (sub_nonpos.mpr ht.1)] at j
    rw [r,abs_of_nonpos (sub_nonpos.mpr ht.2)] at k
    linarith
  linarith [segment_disp S.hyp (bd x a) (bd y b) bt,S.room,S.pos]

end Engel.Stage
