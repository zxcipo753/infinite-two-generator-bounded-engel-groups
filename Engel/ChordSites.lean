module

public import Engel.RowWindow

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {γ : ℝ → Y.X} {A D e f u v t s w : ℝ}

def On (A t : ℝ) := 0 ≤ t ∧ t ≤ A

def Located (γ : ℝ → Y.X) (A e : ℝ) (p : Y.X) (u : ℝ) :=
  On A u ∧ dist p (γ u) ≤ e

theorem Ruler.spacing (r : Y.Ruler γ A) (hu : On A u) (hv : On A v) :
    dist (γ u) (γ v) = |u-v| := r.metric u v hu.1 hu.2 hv.1 hv.2

theorem Located.relax {x : Y.X} (h : Located γ A e x u) (le : e ≤ f) : Located γ A f x u :=
  ⟨h.1,h.2.trans le⟩

theorem Located.transfer {x y : Y.X} (h : Located γ A e x u) (b : dist y x + e ≤ f) :
    Located γ A f y u := ⟨h.1,by linarith [h.2,dist_triangle y x (γ u)]⟩

theorem ruler_cut (hyp : Hyperbolic Y.X D) {a b p z : Y.X} {k : ℝ}
    (bt : dist a z + dist z b = dist a b)
    (l : dist a p ≤ dist a z + k) (h : dist b p ≤ dist z b + k) :
    dist p z ≤ k+2*D := by
  have i := hyp p z b a
  rw [gp,gp,gp,dist_comm p b] at i
  rcases le_total (dist a p + dist a b - dist b p) (dist a z + dist a b - dist z b) with j|j
  · rw [min_eq_left (by linarith)] at i; linarith
  rw [min_eq_right (by linarith)] at i; linarith

theorem Ruler.interpolate (r : Y.Ruler γ A) (hyp : Hyperbolic Y.X D)
    {a b z : Y.X} (l : Located γ A e a u) (h : Located γ A e b v)
    (ht : On A t) (bt : |u-t| + |v-t| = |u-v|)
    (d₁ : dist a z ≤ |u-t|+f) (d₂ : dist b z ≤ |v-t|+f) :
    Located γ A (e+f+2*D) z t := by
  refine ⟨ht,ruler_cut hyp (a := γ u) (b := γ v) ?_ ?_ ?_⟩
  · rw [dist_comm (γ t) (γ v),r.spacing l.1 ht,r.spacing h.1 ht,r.spacing l.1 h.1,bt]
  · rw [r.spacing l.1 ht]
    linarith [l.2,dist_triangle (γ u) a z,dist_comm a (γ u)]
  rw [dist_comm (γ t) (γ v),r.spacing h.1 ht]
  linarith [h.2,dist_triangle (γ v) b z,dist_comm b (γ v)]

def tips (x y : Y.X) (i : Bool) := if i then y else x

theorem Fits.relax {p q : Bool → Y.X} (h : Y.Fits p q e) (le : e ≤ f) : Y.Fits p q f := by
  obtain ⟨g,b⟩ := h
  exact ⟨g,fun i => (b i).trans le⟩

theorem Fits.both {x y a b : Y.X} {g : Y.G}
    (l : dist (g • x) a ≤ e) (r : dist (g • y) b ≤ e) :
    Y.Fits (tips x y) (tips a b) e := by
  refine ⟨g,?_⟩
  rintro (_|_)
  · exact l
  exact r

theorem Fits.reversed {x y a b : Y.X} (h : Y.Fits (tips x y) (tips a b) e) :
    Y.Fits (tips y x) (tips b a) e := by
  obtain ⟨g,t⟩ := h
  exact Fits.both (g := g) (t true) (t false)

theorem Fits.two {x y a b : Y.X} (h : Y.Fits (tips x y) (tips a b) e) :
    ∃ g : Y.G, dist (g • x) a ≤ e ∧ dist (g • y) b ≤ e := by
  obtain ⟨g,t⟩ := h
  exact ⟨g,t false,t true⟩

theorem ends_eq (γ : ℝ → Y.X) (u w : ℝ) :
    Y.ends γ u w = tips (γ (u-w)) (γ (u+w)) := by
  funext i; cases i <;> rfl

theorem ends_flip (γ : ℝ → Y.X) (u w : ℝ) :
    (fun i => Y.ends γ u w (!i)) = Y.ends γ u (-w) := by
  funext i; cases i <;> simp [ends]

theorem Ruler.transport (r : Y.Ruler γ A) (hyp : Hyperbolic Y.X D)
    {g : Y.G} {a b : ℝ} (l : Located γ A e (g • γ a) u) (h : Located γ A e (g • γ b) v)
    (ha : On A a) (hb : On A b) (hs : On A s) (ht : On A t)
    (bt : |u-t| + |v-t| = |u-v|) (ds : |a-s| = |u-t|) (dt : |b-s| = |v-t|) :
    dist (g • γ s) (γ t) ≤ e+2*D := by
  have k := r.interpolate hyp (z := g • γ s) (f := 0) l h ht bt
    (by rw [Y.iso,r.spacing ha hs,ds,add_zero]) (by rw [Y.iso,r.spacing hb hs,dt,add_zero])
  simpa only [add_zero] using k.2

end Engel.Stage
