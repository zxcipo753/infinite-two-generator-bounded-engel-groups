module

public import Engel.PoleWords
public import Engel.SyllablePath

@[expose] public section

namespace Engel.Stage.TwoPoles
open Factors
variable {Y : Stage} {C : Type} [Group C] {D ρ d R : ℝ}
    (P : TwoPoles Y C D ρ d R)

theorem jump_all (b) (a : C) : Y.disp (P.f (inc b a)) (P.p b) ≤ 4*ρ := by
  by_cases h : a = 1
  · rw [h,map_one,map_one,disp,one_smul,dist_self]
    linarith [P.delta,P.scale]
  exact P.jump b a h

variable [DecidableEq C]

/-- Select one point for each factor coset by removing a terminal
letter of that factor. The action need only move a pole a little. -/
def vertices : Set Y.X :=
  {x | ∃ (w : Factors.Star C) (b : Bool), first w⁻¹ ≠ some b ∧ P.f w • P.p b = x}

theorem near_pole (w : Factors.Star C) (b : Bool) :
    ∃ x ∈ P.vertices, dist (P.f w • P.p b) x ≤ 4*ρ := by
  obtain ⟨v,t,a,h⟩ := trim_pole b w
  refine ⟨_,⟨v,b,t,rfl⟩,?_⟩
  rw [h,map_mul,mul_smul,Y.iso,dist_comm]
  exact P.jump_all _ _

/-- The two ends of each step use a single translate. The products
use the nontrivial rotation at the interior vertex of the spelling. -/
theorem path_labels {x y : Y.X} (hx : x ∈ P.vertices) (hy : y ∈ P.vertices) :
    ∃ (n : ℕ) (v : ℕ → Y.X), v 0 = x ∧ v n = y ∧ Broken v n (15*ρ) D ∧
      (∀ i ≤ n, ∃ p ∈ P.vertices, dist (v i) p ≤ 4*ρ) ∧
      ∃ (w : ℕ → Factors.Star C) (j : ℕ → Bool),
        (∀ i < n, dist (v i) (P.f (w i) • P.p (j i)) ≤ 4*ρ ∧
          dist (v (i+1)) (P.f (w i) • P.p (!(j i))) ≤ 4*ρ) ∧
        ∀ i, i+1 < n → j (i+1) = !(j i) ∧ ∃ z : C, z ≠ 1 ∧
          w (i+1) = w i * inc (j (i+1)) z := by
  obtain ⟨s,b,hs,rfl⟩ := hx
  obtain ⟨t,c,ht,rfl⟩ := hy
  obtain ⟨n,endSide,a,z,nz,prod⟩ := pole_spelling b c (s⁻¹*t)
  let w i := s * partialProd (fun i => inc (side b i) (a i)) i
  have last : w n * inc c z = t := by
    unfold w
    rw [mul_assoc,prod,mul_inv_cancel_left]
  have start : w 0 = s := mul_one s
  have step (i : ℕ) : w (i+1) = w i * inc (side b i) (a i) := by
    unfold w; rw [partialProd,mul_assoc]
  let v i := if i = n then P.f t • P.p c else P.f (w i) • P.p (side b i)
  have raw (i) (hi : i < n) : v i = P.f (w i) • P.p (side b i) := ite_eq_right (ne_of_lt hi)
  have finish : v n = P.f t • P.p c := ite_eq_left rfl
  have initial : v 0 = P.f s • P.p b := by
    by_cases h : 0 = n
    · subst n
      change b = c at endSide
      subst c
      rw [start] at last
      rw [finish,pole_unique hs ht z last]
    rw [raw _ (Nat.pos_of_ne_zero (Ne.symm h)),start]; rfl
  have e₁ (i) (hi : i < n) :
      dist (v i) (P.f (w (i+1)) • P.p (side b i)) ≤ 4*ρ := by
    rw [raw i hi,step,map_mul P.f (w i) (inc _ _),mul_smul,Y.iso]
    exact P.jump_all _ _
  have e₂ (i) (hi : i ≤ n) :
      dist (v i) (P.f (w i) • P.p (side b i)) ≤ 4*ρ := by
    rcases hi.eq_or_lt with rfl|lt
    · rw [finish,endSide,← last,map_mul,mul_smul,Y.iso,dist_comm]
      exact P.jump_all _ _
    rw [raw i lt,dist_self]; linarith [P.delta,P.scale]
  refine ⟨n,v,initial,finish,⟨P.delta.le,by linarith [P.delta,P.scale],P.hyp,?_,?_⟩,?_,?_⟩
  · intro i hi
    let p := P.f (w (i+1)) • P.p (side b i)
    let q := P.f (w (i+2)) • P.p (side b (i+2))
    have turn : gp p q (v (i+1)) ≤ 7*ρ := by
      unfold p q
      rw [raw _ (by omega),step (i+1),map_mul P.f (w (i+1)) (inc _ _),mul_smul,gp_iso,side_next b (i+1)]
      have e := P.turn (side b (i+1)) (a (i+1)) (nz _ (by omega) hi)
      rw [side_next b i,Bool.not_not] at e ⊢; assumption
    have i₁ : dist (v i) p ≤ 4*ρ := e₁ i (by omega)
    have i₂ : dist (v (i+2)) q ≤ 4*ρ := e₂ _ hi
    have k := Cone.gp_change (v (i+2)) (v i) p (v (i+1))
    rw [gp_comm,gp_comm (v (i+2))] at k
    linarith [Cone.gp_change p (v (i+2)) q (v (i+1))]
  · intro i _ hi
    have k := dist_triangle (P.f (w (i+1)) • P.p (side b i)) (v i) (v (i+1))
    rw [raw _ hi,side_next,Y.iso,dist_comm _ (v i)] at k
    rw [raw _ hi,side_next]
    linarith [e₁ i (by omega),(P.edge (side b i)).1,P.allowance,P.gap,P.delta,P.scale]
  · intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · rw [finish]
      exact P.near_pole t c
    rw [raw i lt]
    exact P.near_pole _ _
  refine ⟨fun i => w (i+1),side b,?_,fun i hi =>
    ⟨side_next b i,a (i+1),nz _ (by omega) hi,step (i+1)⟩⟩
  intro i hi
  refine ⟨e₁ i hi,?_⟩
  rw [← side_next]
  exact e₂ _ hi

theorem path {x y : Y.X} (hx : x ∈ P.vertices) (hy : y ∈ P.vertices) :
    ∃ (n : ℕ) (v : ℕ → Y.X), v 0 = x ∧ v n = y ∧ Broken v n (15*ρ) D ∧
      (∀ i ≤ n, ∃ p ∈ P.vertices, dist (v i) p ≤ 4*ρ) ∧
      ∀ i < n, ∃ (w : Factors.Star C) (j : Bool),
        dist (v i) (P.f w • P.p j) ≤ 4*ρ ∧
        dist (v (i+1)) (P.f w • P.p (!j)) ≤ 4*ρ := by
  obtain ⟨n,v,l,r,br,near,w,j,bound,_⟩ := P.path_labels hx hy
  exact ⟨n,v,l,r,br,near,fun i hi => ⟨w i,j i,bound i hi⟩⟩

end Engel.Stage.TwoPoles
