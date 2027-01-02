module

public import Engel.TreeIntervals

@[expose] public section

namespace Engel.Cone.Tree
variable {I X : Type} [MetricSpace X] {D : ℝ}

/-- The product between the ends of a three-edge path. -/
theorem three_links (hd : 0 ≤ D) (hyp : Hyperbolic X D) (o x a b y : X) (t : ℝ)
    (u : t ≤ gp x a o) (v : t ≤ gp a b o) (w : t ≤ gp b y o) :
    t - 2*D ≤ gp x y o := by
  have e := hyp x b a o
  rw [gp_comm b a] at e
  have p : t - D ≤ gp x b o := (sub_le_sub (le_min u v) (le_refl D)).trans e
  have f := hyp x y b o
  rw [gp_comm y b] at f
  linarith [le_min p (show t-D ≤ gp b y o by linarith)]

namespace Chart
variable (A : Chart I X)

def Rep (v : A.Space) (x : X) : Prop :=
  ∃ a : A.Site, A.pt a = v ∧ dist A.root x = a.h ∧ dist x (A.endpt a.i) = dist A.root (A.endpt a.i)-a.h

theorem rep_exists (seg : Segments X) (v : A.Space) : ∃ x : X, A.Rep v x := by
  obtain ⟨a,rfl⟩ := A.names v
  obtain ⟨x,_,h,g⟩ := seg _ _ a.h a.lo a.hi
  exact ⟨x,a,rfl,h,g⟩

noncomputable def last (i : I) := A.pt ⟨i,dist A.root (A.endpt i),dist_nonneg,le_rfl⟩

theorem last_rep (i : I) : A.Rep (A.last i) (A.endpt i) :=
  ⟨⟨i,_,dist_nonneg,le_rfl⟩,rfl,rfl,by simp⟩

theorem last_short (i j : I) : dist (A.last i) (A.last j) ≤ dist (A.endpt i) (A.endpt j) := by
  have l := via_le A.root A.endpt A.pivots i j
  have r := via_le A.root A.endpt A.pivots j i
  rw [via_comm] at r
  have h := via_ge A.root A.endpt A.pivots i j
  unfold gp at h
  unfold last
  rw [metric,gap,common,branch,min_eq_right (le_min l r)]
  dsimp only
  linarith

theorem approximation (hd : 0 ≤ D) (hyp : Hyperbolic X D)
    {v w : A.Space} {x y : X} (vx : A.Rep v x) (wy : A.Rep w y) :
    |dist x y - dist v w| ≤ 2*A.pivots.length*D+4*D := by
  obtain ⟨a,rfl,ax,xa⟩ := vx
  obtain ⟨b,rfl,by',yb⟩ := wy
  have ax' : gp x (A.endpt a.i) A.root = a.h := by unfold gp; linarith
  have by'' : gp y (A.endpt b.i) A.root = b.h := by unfold gp; linarith
  have lx := A.common_le a b
  have ly := A.common_le b a
  rw [A.common_comm b a] at ly
  let t := (A.pivots.length:ℝ)*D
  have nn : 0 ≤ t := mul_nonneg (by positivity) hd
  have e : A.common a b ≤ gp (A.endpt a.i) (A.endpt b.i) A.root + t :=
    (min_le_right _ _).trans (via_error _ _ hd hyp _ _ _)
  have low := three_links hd hyp A.root x (A.endpt a.i) (A.endpt b.i) y
    (A.common a b-t) (by linarith) (by linarith) (by rw [gp_comm]; linarith)
  have hx : gp x y A.root ≤ a.h := by unfold gp; linarith [dist_triangle A.root x y]
  have hy : gp x y A.root ≤ b.h := by
    unfold gp; linarith [dist_triangle A.root y x,dist_comm x y]
  have high : gp x y A.root - 2*D ≤ A.common a b := by
    apply le_min (le_min (by linarith) (by linarith))
    exact (three_links hd hyp A.root (A.endpt a.i) x y (A.endpt b.i) _
      (by rw [gp_comm (A.endpt a.i) x]; linarith) le_rfl (by linarith)).trans (via_ge _ _ _ _ _)
  rw [metric,gap,abs_le]
  unfold gp at low high
  unfold t at nn low
  constructor <;> linarith

set_option exponentiation.threshold 1100 in
theorem numerical (hd : 0 < D) (small : D ≤ 1/10^1000) (hyp : Hyperbolic X D)
    (count : A.pivots.length ≤ 10^60) {v w : A.Space} {x y : X}
    (vx : A.Rep v x) (wy : A.Rep w y) :
    |dist x y - dist v w| ≤ 1/10^900 := by
  have l : (A.pivots.length:ℝ) ≤ 10^60 := by exact_mod_cast count
  apply (A.approximation hd.le hyp vx wy).trans
  linarith [mul_le_mul_of_nonneg_right l hd.le]

end Chart
end Engel.Cone.Tree
