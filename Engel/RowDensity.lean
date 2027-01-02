module

public import Engel.PolePaths
public import Engel.OrbitHull

@[expose] public section

namespace Engel.Stage
open Cone Metric Subgroup
variable {Y : Stage} {D L q : ℝ} {n : ℕ} {v : ℕ → Y.X}

/-- Reverse proximity. A point of small product with respect to the
ends lies close to a vertex of a broken path of bounded mesh. -/
theorem vertex_near_chord (br : Broken v n q D) (room : q+10*D ≤ L)
    (pos : 0 < L) (mesh : ∀ i < n, dist (v i) (v (i+1)) ≤ 4*L)
    (x : Y.X) (low : gp (v 0) (v n) x ≤ 3*D) :
    ∃ i ≤ n, dist x (v i) ≤ 4*L := by
  by_contra! far
  have hd := br.delta
  have hq := br.bound
  have high (i : ℕ) (hi : i ≤ n) : 5*D < gp (v 0) (v i) x := by
    induction i with
    | zero =>
      rw [gp,dist_self]
      linarith [far 0 hi]
    | succ i ih =>
      have prev := ih (by omega)
      have same := gp_turn br.hyp low (by linarith : 3*D+D < gp (v 0) (v i) x)
      have edge : 3*D+D+D < gp (v i) (v (i+1)) x := by
        rw [gp]
        linarith [far i (by omega),far (i+1) hi,mesh i hi]
      rw [gp_comm] at same
      have opp := gp_turn br.hyp same edge
      have sum : gp (v 0) (v (i+1)) x + gp (v n) (v (i+1)) x =
          dist x (v (i+1)) + gp (v 0) (v n) x - gp (v 0) (v n) (v (i+1)) := by
        unfold gp
        rw [dist_comm (v 0) (v (i+1)),dist_comm (v n) (v (i+1))]
        ring
      linarith [far (i+1) hi,br.vertex (Nat.zero_le (i+1)) hi le_rfl,gp_nonneg (v 0) (v n) x]
  linarith [high n le_rfl]

theorem finiteExtension.core {H E : Subgroup Y.G} (ext : Y.finiteExtension H E)
    (x : Y.X) : Y.LineCore (Y.orbitSet E Y.base) ⊆ Y.LineCore (Y.orbitSet H x) := by
  rw [orbit_core_base E Y.base x]
  obtain ⟨_,K,fin,norm,form⟩ := ext
  obtain ⟨B,bd⟩ := (Set.finite_range (fun k : K => Y.disp k.val x)).bddAbove
  apply core_nearby (B := B)
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨k,hk,z,hz,rfl⟩ := form g hg
  have mem : z⁻¹*k*z ∈ K := by
    simpa only [inv_inv] using (mem_normalizer_iff.mp (norm (H.inv_mem hz)) k).mp hk
  refine ⟨z • x,⟨z,hz,rfl⟩,?_⟩
  have small : Y.disp (z⁻¹*k*z) x ≤ B := bd (Set.mem_range_self (⟨_,mem⟩ : K))
  rw [disp,mul_smul,mul_smul,← Y.iso z x,smul_inv_smul] at small
  rw [mul_smul,dist_comm]
  exact small

namespace TwoPoles
variable {C : Type} [Group C] [DecidableEq C] {ρ d R : ℝ} (P : TwoPoles Y C D ρ d R)

theorem vertex_core {E : Subgroup Y.G} (ext : Y.finiteExtension P.f.range E) :
    Y.LineCore (Y.orbitSet E Y.base) ⊆ Y.LineCore P.vertices := by
  refine (ext.core (P.p false)).trans (core_nearby (B := 4*ρ) ?_)
  rintro _ ⟨_,⟨w,rfl⟩,rfl⟩
  exact P.near_pole w false

omit [DecidableEq C] in
theorem mesh {x y : Y.X} {w : Factors.Star C} {j : Bool}
    (hx : dist x (P.f w • P.p j) ≤ 4*ρ) (hy : dist y (P.f w • P.p (!j)) ≤ 4*ρ)
    (cap : d+R ≤ 4*L) : dist x y ≤ 4*L := by
  have t := dist_triangle (P.f w • P.p j) (P.f w • P.p (!j)) y
  rw [Y.iso,dist_comm (P.f w • P.p (!j)) y] at t
  linarith [dist_triangle x (P.f w • P.p j) y,(P.edge j).2,P.allowance,P.delta,P.scale]

theorem dense {E : Subgroup Y.G} (ext : Y.finiteExtension P.f.range E)
    (ne : (Y.LineCore (Y.orbitSet E Y.base)).Nonempty)
    (cap : d+R ≤ 4*L) (room : 10^5*ρ ≤ L) (x : Y.X) (hx : x ∈ Y.orbitHull D E) :
    ∃ u ∈ P.vertices, dist u x ≤ 5*L := by
  have hd := P.delta
  have scale := P.scale
  change infDist x (Y.LineCore (Y.orbitSet E Y.base)) ≤ 10000*D at hx
  obtain ⟨z,hz,dz⟩ := (infDist_lt_iff ne).mp (show infDist x _ < 10001*D by linarith)
  have core := P.vertex_core ext hz
  obtain ⟨a,ha,_⟩ := P.near_pole 1 false
  obtain ⟨b,hb,_,ang⟩ := away_from_core P.hyp hd.le core a 0
  have low : gp a b z ≤ 3*D := by
    linarith [gp_side b a z,gp_comm z b a,gp_comm a b z]
  obtain ⟨n,v,rfl,rfl,br,near,step⟩ := P.path ha hb
  have len (i) (hi : i < n) : dist (v i) (v (i+1)) ≤ 4*L := by
    obtain ⟨_,_,l,r⟩ := step i hi
    exact P.mesh l r cap
  obtain ⟨i,hi,di⟩ := vertex_near_chord br (by linarith : 15*ρ+10*D ≤ L)
    (by linarith) len z low
  obtain ⟨u,hu,du⟩ := near i hi
  exact ⟨u,hu,by linarith [dist_triangle x z u,dist_triangle z (v i) u,dist_comm x u]⟩

end TwoPoles
end Engel.Stage
