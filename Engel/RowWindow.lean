module

public import Engel.OverlapChord

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {C : Type} [Group C] {x y : Y.X}
    {L D q d R p ρ : ℝ} {γ : ℝ → Y.X} {n : ℕ} {v : ℕ → Y.X}

theorem bracket (left : dist (v 0) x ≤ 6*L) (right : dist (v n) y ≤ 6*L)
    (far : 2000*L < dist x y) (lo : 800*L ≤ p) (up : p ≤ 1200*L) (pos : 0 < L)
    (mesh : ∀ i < n, dist (v i) (v (i+1)) ≤ 4*L) :
    ∃ i, i+3 ≤ n ∧ dist x (v (i+1)) ≤ p ∧ p < dist x (v (i+2)) ∧
      ∀ j, i ≤ j → j ≤ i+3 → 500*L ≤ dist x (v j) ∧ dist x (v j) ≤ 1500*L := by
  classical
  have endFar : p+4*L < dist x (v n) := by linarith [dist_triangle x (v n) y]
  have ex : ∃ j, p < dist x (v j) := ⟨n,by linarith⟩
  have hi := Nat.find_min' ex (m := n) (by linarith)
  have h := Nat.find_spec ex
  have grow (i) (hi : i < n) : dist x (v (i+1)) ≤ dist x (v i) + 4*L ∧
      dist x (v i) ≤ dist x (v (i+1)) + 4*L := by
    constructor <;> linarith [mesh i hi,dist_triangle x (v i) (v (i+1)),
      dist_triangle_right x (v i) (v (i+1))]
  have low : 2 ≤ Nat.find ex := by
    rw [dist_comm] at left
    by_contra! bad
    rcases (show Nat.find ex = 0 ∨ Nat.find ex = 1 by omega) with e|e
    · rw [e] at h; linarith
    rw [e] at h
    linarith [(grow 0 (by omega)).1]
  obtain ⟨i,e⟩ : ∃ i, Nat.find ex = i+2 := ⟨Nat.find ex - 2,by omega⟩
  have prev := not_lt.mp (Nat.find_min ex (m := i+1) (by omega))
  rw [e] at h
  obtain ⟨h₁,h₂⟩ := grow (i+1) (by omega)
  have lt : i+2 < n := by
    by_contra! bad
    rw [show n = i+2 by omega] at endFar
    linarith
  obtain ⟨h₃,h₄⟩ := grow i (by omega)
  obtain ⟨h₅,h₆⟩ := grow (i+2) lt
  refine ⟨i,lt,prev,h,fun j hj hk => ?_⟩
  rcases (show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 by omega) with rfl|rfl|rfl|rfl <;>
    constructor <;> linarith

theorem local_coordinate (br : Broken v n q D) (hd : 0 < D)
    (size : 2*(q+10*D) ≤ R) (big : 100*(q+10*D) ≤ L)
    (r : Y.Ruler γ (dist x y)) (l : γ 0 = x) (h : γ (dist x y) = y)
    (left : dist (v 0) x ≤ 6*L) (right : dist (v n) y ≤ 6*L)
    (far : 2000*L < dist x y) (i : ℕ) (hi : i < n)
    (lo : 500*L ≤ dist x (v i)) (up : dist x (v i) ≤ 1500*L)
    (len : |dist (v i) (v (i+1)) - d| ≤ R) :
    dist (v i) (γ (dist x (v i))) ≤ R ∧
    |dist x (v (i+1)) - (dist x (v i)+d)| ≤ 2*R := by
  obtain ⟨a,b⟩ := abs_le.mp len
  exact ⟨(row_project br hd big r l h left right far i hi.le lo up).trans (by linarith),
    abs_le.mpr ⟨by linarith [row_increment br hd big left i hi lo],
      by linarith [dist_triangle x (v i) (v (i+1)),br.bound]⟩⟩

namespace TwoPoles
open Factors
variable (P : TwoPoles Y C D ρ d R)

def EdgeAt (γ : ℝ → Y.X) (o : ℝ) (s : Factors.Star C) (j : Bool) : Prop :=
  dist (P.f s • P.p j) (γ o) ≤ 10*R ∧ dist (P.f s • P.p (!j)) (γ (o+d)) ≤ 10*R

def Window (γ : ℝ → Y.X) (o : ℝ) : Prop :=
  ∃ (w : Factors.Star C) (j : Bool) (a b : C), a ≠ 1 ∧ b ≠ 1 ∧
    P.EdgeAt γ (o-d) (w * inc j a) (!j) ∧ P.EdgeAt γ o w j ∧
    P.EdgeAt γ (o+d) (w * inc (!j) b) (!j)

theorem step_error {s t : Y.X} {w : Factors.Star C} {j : Bool}
    (a : dist s (P.f w • P.p j) ≤ 4*ρ) (b : dist t (P.f w • P.p (!j)) ≤ 4*ρ) :
    |dist s t - d| ≤ R := by
  let u := P.f w • P.p j
  let z := P.f w • P.p (!j)
  have e : d-R/2 ≤ dist u z ∧ dist u z ≤ d+R/2 := by unfold u z; rw [Y.iso]; exact P.edge j
  change dist s u ≤ _ at a
  change dist t z ≤ _ at b
  exact abs_le.mpr ⟨by linarith [P.allowance,dist_triangle u s z,dist_triangle s t z,dist_comm u s],
    by linarith [P.allowance,dist_triangle s u t,dist_triangle_right u t z]⟩

theorem window [DecidableEq C] (r : Y.Ruler γ (dist x y)) (l : γ 0 = x) (h : γ (dist x y) = y)
    (far : 2000*L < dist x y) (lo : 800*L ≤ p) (up : p ≤ 1200*L)
    (big : 10^5*R ≤ L) (cap : d+R ≤ 4*L)
    {s t : Y.X} (hs : s ∈ P.vertices) (ht : t ∈ P.vertices)
    (sx : dist s x ≤ 6*L) (ty : dist t y ≤ 6*L) :
    ∃ o, o ≤ p ∧ p ≤ o+d+2*R ∧ P.Window γ o := by
  have hd := P.delta
  have sc := P.scale
  have al := P.allowance
  obtain ⟨n,v,rfl,rfl,br,_,w,j,edge,join⟩ := P.path_labels hs ht
  have len (i) (hi : i < n) := P.step_error (edge i hi).1 (edge i hi).2
  obtain ⟨i,hi,le,lt,mid⟩ := bracket sx ty far lo up (by linarith)
    (fun k hk => P.mesh (edge k hk).1 (edge k hk).2 cap)
  let c := fun k => dist x (v k)
  have incs (k) (hk : i ≤ k) (kk : k < i+3) : |c (k+1) - (c k + d)| ≤ 2*R :=
    (local_coordinate br hd (by linarith : 2*(15*ρ+10*D) ≤ R) (by linarith : 100*(15*ρ+10*D) ≤ L)
      r l h sx ty far k (by omega) (mid k hk kk.le).1 (mid k hk kk.le).2 (len k (by omega))).2
  have near (k) (hk : i ≤ k) (kk : k ≤ i+3) (u : ℝ) (e : |c k-u| ≤ 4*R)
      (z : Y.X) (dz : dist (v k) z ≤ 4*ρ) : dist z (γ u) ≤ 10*R := by
    obtain ⟨a,b⟩ := mid k hk kk
    have pr := row_project br hd (by linarith : 100*(15*ρ+10*D) ≤ L)
      r l h sx ty far k (by omega) a b
    change dist (v k) (γ (c k)) ≤ _ at pr
    change 500*L ≤ c k at a
    change c k ≤ 1500*L at b
    have e' := abs_le.mp e
    have m := r.metric (c k) u (by linarith) (by linarith) (by linarith) (by linarith)
    linarith [dist_triangle z (v k) (γ u),dist_triangle (v k) (γ (c k)) (γ u),dist_comm z (v k)]
  have place (k) (hk : i ≤ k) (kk : k < i+3) (u : ℝ) (e : |c k-u| ≤ 2*R) :
      P.EdgeAt γ u (w k) (j k) := by
    refine ⟨near k hk kk.le u (by linarith) _ (edge k (by omega)).1,
      near (k+1) (by omega) kk (u+d) ?_ _ (edge k (by omega)).2⟩
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp e,abs_le.mp (incs k hk kk)]
  let o := c (i+1)
  have e := incs (i+1) (by omega) (by omega)
  have left := place i le_rfl (by omega) (o-d) (by
    unfold o; apply abs_le.mpr; constructor <;> linarith [abs_le.mp (incs i le_rfl (by omega))])
  have central := place (i+1) (by omega) (by omega) o (by unfold o; rw [sub_self,abs_zero]; linarith)
  have right := place (i+2) (by omega) (by omega) (o+d) e
  obtain ⟨j₁,a,na,wa⟩ := join i (by omega)
  obtain ⟨j₂,b,nb,wb⟩ := join (i+1) (by omega)
  change p < c (i+2) at lt
  refine ⟨o,le,by unfold o; linarith [abs_le.mp e],w (i+1),j (i+1),a⁻¹,b,
    inv_ne_one.mpr na,nb,?_,central,?_⟩
  · rw [map_inv,wa,mul_inv_cancel_right,j₁,Bool.not_not]; exact left
  rw [wb,j₂] at right
  exact right

end TwoPoles
end Engel.Stage
