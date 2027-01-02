module

public import Engel.Alternating
public import Engel.PeriodicRow
public import Engel.Cone

@[expose] public section

namespace Engel.Stage
open Factors Subgroup
variable {Y : Stage} {C : Type} [Group C] {D ρ d R : ℝ}

/-- Local data on a single edge. We allow a change of representative
by 4ρ at each vertex. -/
structure TwoPoles (Y : Stage) (C : Type) [Group C] (D ρ d R : ℝ) where
  p : Bool → Y.X
  f : Factors.Star C →* Y.G
  hyp : Hyperbolic Y.X D
  delta : 0 < D
  scale : D ≤ ρ
  allowance : 100*ρ ≤ R
  gap : R < d
  edge : ∀ b, d-R/2 ≤ dist (p b) (p (!b)) ∧ dist (p b) (p (!b)) ≤ d+R/2
  jump : ∀ b a, a ≠ 1 → Y.disp (f (inc b a)) (p b) ≤ 4*ρ
  turn : ∀ b a, a ≠ 1 → gp (p (!b)) (f (inc b a) • p (!b)) (p b) ≤ 7*ρ

namespace TwoPoles
variable (P : TwoPoles Y C D ρ d R)
include P

theorem step (b : Bool) (a : C) (ha : a ≠ 1) :
    d-R/2-4*ρ ≤ dist (P.p b) (P.f (inc b a) • P.p (!b)) ∧
    dist (P.p b) (P.f (inc b a) • P.p (!b)) ≤ d+R/2+4*ρ := by
  let h := P.f (inc b a)
  have e : dist (P.p b) (h • P.p b) ≤ 4*ρ := P.jump b a ha
  have x := P.edge b
  change d-R/2-4*ρ ≤ dist (P.p b) (h • P.p (!b)) ∧ dist (P.p b) (h • P.p (!b)) ≤ _
  constructor <;> linarith [Y.iso h (P.p b) (P.p (!b)),x.1,x.2,
    dist_triangle (P.p b) (h • P.p b) (h • P.p (!b)),
    dist_triangle (h • P.p b) (P.p b) (h • P.p (!b)),dist_comm (P.p b) (h • P.p b)]

theorem next (b : Bool) (a c : C) (ha : a ≠ 1) (hc : c ≠ 1) :
    gp (P.p b) (P.f (inc b a) • P.f (inc (!b) c) • P.p b)
      (P.f (inc b a) • P.p (!b)) ≤ 11*ρ := by
  have t := P.turn (!b) c hc
  rw [Bool.not_not] at t
  rw [← gp_iso (P.f (inc b a)),gp_comm] at t
  rw [gp_comm]
  exact (Cone.gp_change _ _ (P.f (inc b a) • P.p b) _).trans
    (by have e := P.jump b a ha; unfold disp at e; linarith)

variable [DecidableEq C]

/-- Read a cyclically reduced normal form repeatedly, translating each
source by the product *before* the next letter. -/
theorem develop {w : Factors.Star C} (cyc : CyclicWord w) :
    Nonempty (Y.PeriodicRow (P.f w) (len w) D (11*ρ) (d-R/2-4*ρ) (d+R/2+4*ρ)) := by
  obtain ⟨b,per,f,good,prod⟩ := cyclic_spelling cyc
  let k := len w
  have hk : 0 < k := by have h := cyc.1; unfold k; omega
  let a := fun i => f (i%k)
  let letter := fun i => inc (side b i) (a i)
  let u := fun i => P.f (partialProd letter i)
  let v := fun i => u i • P.p (side b i)
  have nz (i) : a i ≠ 1 := good _ (Nat.mod_lt i hk)
  have act (i : ℕ) : u (i+1) = u i * P.f (inc (side b i) (a i)) := by
    unfold u; rw [partialProd,map_mul]
  have endpoint (n : ℕ) : v (k*n) = P.f w ^ n • v 0 := by
    have e : letter = fun i => inc (side b (i%k)) (f (i%k)) := by
      funext i
      rw [side_periodic hk per]
    have z := partial_repeat (fun i => inc (side b i) (f i)) k n
    rw [show partialProd (fun i => inc (side b i) (f i)) k = w from prod,← e] at z
    have sh : side b (k*n) = b := by
      rw [← side_periodic hk per (k*n),Nat.mul_mod_right]; rfl
    simp only [v,u,z,sh,partialProd,side,map_one,one_smul,map_pow]
  refine ⟨⟨v,hk,endpoint,?_,?_,by linarith [P.delta,P.scale],by
    linarith [P.allowance,P.gap,P.delta,P.scale]⟩⟩
  · intro i
    dsimp only [v]
    rw [act (i+1),act i,side_next b (i+1),side_next b i,Bool.not_not,
      mul_smul,mul_smul,mul_smul,gp_iso]
    exact P.next _ _ _ (nz i) (nz (i+1))
  intro i
  dsimp only [v]
  rw [act,side_next,mul_smul,Y.iso]
  exact P.step _ _ (nz i)

theorem speed {w : Factors.Star C} (cyc : CyclicWord w) {t : ℝ} (st : Y.Stable (P.f w) t) :
    (len w:ℝ)*(d-R) ≤ t ∧ t ≤ (len w:ℝ)*(d+R) := by
  obtain ⟨r⟩ := P.develop cyc
  have f := r.speed P.delta.le P.hyp st
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith [P.allowance,P.scale,P.delta] :
    d-R ≤ d-R/2-4*ρ-2*(11*ρ+D)) (Nat.cast_nonneg _)).trans f.1,
    f.2.trans (mul_le_mul_of_nonneg_left (by linarith [P.allowance,P.scale,P.delta]) (Nat.cast_nonneg _))⟩

theorem positive {w : Factors.Star C} (cyc : CyclicWord w) :
    ∃ t, 0 < t ∧ Y.Stable (P.f w) t := by
  obtain ⟨t,_,st⟩ := stable_exists (Y := Y) (P.f w)
  have lo := P.speed cyc st
  exact ⟨t,(mul_pos (Nat.cast_pos.mpr (by have := cyc.1; omega))
    (sub_pos.mpr P.gap)).trans_le lo.1,st⟩

theorem injective : Function.Injective P.f := by
  suffices z : ∀ w, P.f w = 1 → w = 1 by
    intro a b eq
    exact mul_inv_eq_one.mp (z _ (by rw [map_mul,map_inv,eq,mul_inv_cancel]))
  intro w hw
  by_contra ne
  rcases cyclic_reduction w ne with ⟨b,a,ha,h⟩|⟨z,h,cyc⟩
  · obtain ⟨u,e⟩ := isConj_iff.mp h
    have eq := congrArg P.f e
    rw [map_mul,map_mul,map_inv,hw,mul_one,mul_inv_cancel] at eq
    have t := P.turn b a ha
    rw [← eq,one_smul,gp,dist_self] at t
    linarith [P.allowance,P.gap,P.delta,P.scale,(P.edge b).1]
  obtain ⟨t,pos,st⟩ := P.positive cyc
  obtain ⟨u,e⟩ := isConj_iff.mp h
  have eq := congrArg P.f e
  rw [map_mul,map_mul,map_inv,hw,mul_one,mul_inv_cancel] at eq
  rw [← eq] at st
  exact stable_infinite st pos (by simp)

end TwoPoles
end Engel.Stage
