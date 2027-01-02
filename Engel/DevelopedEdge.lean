module

public import Engel.Edge

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {D ρ ℓ : ℝ} {x y q s : Y.X} {T : Set Y.X} {g : Y.G}

/-- Local test at the end of one incident edge. -/
def Swing (Y : Stage) (ρ ℓ : ℝ) (q s : Y.X) (g : Y.G) : Prop :=
  Y.disp g q ≤ 4*ρ ∧ 2*ℓ-5*ρ ≤ Y.disp g s

theorem Swing.inv (h : Y.Swing ρ ℓ q s g) : Y.Swing ρ ℓ q s g⁻¹ := by
  simpa only [Swing,disp_inv] using h

theorem Swing.conj (h : Y.Swing ρ ℓ q s g) (w : Y.G) :
    Y.Swing ρ ℓ (w • q) (w • s) (w*g*w⁻¹) := by
  unfold Swing disp
  rw [mul_smul,inv_smul_smul,mul_smul,Y.iso,mul_smul,inv_smul_smul,mul_smul,Y.iso]
  exact h

/-- The two incident directions are retained when a path is doubled.
The test is required also for continuations beyond its endpoints. This
allows a uniform error at the trisections, independent of the depth. -/
structure Panel (D ρ ℓ : ℝ) (x y q s : Y.X) (T : Set Y.X) : Prop where
  hyp : Hyperbolic Y.X D
  delta : 0 < D
  scale : D ≤ ρ
  large : 2000*ρ < ℓ
  first : dist x y = ℓ
  last : dist q s = ℓ
  start : ∃ z ∈ T, ℓ/3 ≤ gp y z x
  stop : ∃ z ∈ T, ℓ/3 ≤ gp s z q
  read : ∀ u v, gp y u x ≤ 50*ρ → gp s v q ≤ 50*ρ →
    ∀ z ∈ T, gp u v z ≤ 2*D ∧ ℓ/4 ≤ dist u z ∧ ℓ/4 ≤ dist v z

namespace Panel

theorem unit (hyp : Hyperbolic Y.X D) (hd : 0 < D) (scale : D ≤ ρ)
    (long : 2000*ρ < ℓ) (xy : dist x y = ℓ) {l r : Y.X}
    (xl : dist x l = ℓ/3) (ly : dist l y = ℓ-ℓ/3)
    (xr : dist x r = 2*ℓ/3) (ry : dist r y = ℓ-2*ℓ/3) :
    Panel D ρ ℓ x y y x {l,r} := by
  refine ⟨hyp,hd,scale,long,xy,(dist_comm _ _).trans xy,⟨l,by simp,?_⟩,⟨r,by simp,?_⟩,?_⟩
  · unfold gp; rw [dist_comm y l]; linarith
  · unfold gp; rw [dist_comm y x,dist_comm y r]; linarith
  intro u v hu hv z hz
  have tr : ℓ/3 ≤ dist x z ∧ ℓ/3 ≤ dist y z ∧ dist x z + dist y z = ℓ := by
    rcases hz with rfl|hz
    · rw [dist_comm y z]; exact ⟨by linarith,by linarith,by linarith⟩
    obtain rfl : z = r := hz
    rw [dist_comm y z]; exact ⟨by linarith,by linarith,by linarith⟩
  have side (a b w : Y.X) (ab : dist a b = ℓ) (h : gp b w a ≤ 50*ρ)
      (az : ℓ/3 ≤ dist a z) (line : dist a z + dist b z = ℓ) :
      2*D < gp a w z ∧ ℓ/4 ≤ dist w z := by
    have p := gp_turn hyp h (show 50*ρ+D < gp b z a by unfold gp; linarith)
    have d := gp_side w a z
    rw [gp_comm] at d
    exact ⟨by linarith, by unfold gp at p; linarith [dist_nonneg (x := a) (y := w)]⟩
  obtain ⟨a,b⟩ := side x y u xy hu tr.1 tr.2.2
  obtain ⟨c,d⟩ := side y x v ((dist_comm _ _).trans xy) hv tr.2.1 (by linarith [tr.2.2])
  have e : gp x y z ≤ 0 := by unfold gp; rw [dist_comm z x,dist_comm z y]; linarith [tr.2.2]
  exact ⟨(gp_turn hyp (gp_turn hyp e (by linarith : 0+D < gp x u z))
    (by linarith : 0+D+D < gp y v z)).trans (by linarith),b,d⟩

variable (p : Panel D ρ ℓ x y q s T)
include p

theorem inside (z : Y.X) (hz : z ∈ T) :
    gp x q z ≤ 2*D ∧ ℓ/4 ≤ dist x z ∧ ℓ/4 ≤ dist q z := by
  have h := p.delta.trans_le p.scale
  exact p.read x q (by simp [gp]; linarith [dist_comm x y]) (by simp [gp]; linarith [dist_comm q s]) z hz

theorem directions : ℓ/5 ≤ gp y q x ∧ ℓ/5 ≤ gp s x q := by
  have hd := p.delta
  have big := p.large
  have sc := p.scale
  obtain ⟨a,ha,fa⟩ := p.start
  obtain ⟨b,hb,fb⟩ := p.stop
  have ex := p.inside a ha
  have eq := p.inside b hb
  constructor
  · apply le_trans _ (gp_link p.hyp (r := ℓ/4-2*D) (by linarith : ℓ/4-2*D ≤ gp y a x)
      (show ℓ/4-2*D ≤ gp q a x by linarith [gp_side q a x,dist_comm x a,gp_comm q x a,ex.1,ex.2.1]))
    linarith
  · apply le_trans _ (gp_link p.hyp (r := ℓ/4-2*D) (by linarith : ℓ/4-2*D ≤ gp s b q)
      (show ℓ/4-2*D ≤ gp x b q by linarith [gp_side x b q,dist_comm q b,eq.1,eq.2.2]))
    linarith

theorem span : ℓ/5 ≤ dist x q :=
  p.directions.1.trans ((gp_comm _ _ _).le.trans (gp_upper _ _ _))

theorem turn (h : Y.Swing ρ ℓ q s g) :
    gp s (g • x) q ≤ 6*ρ ∧ gp x (g • x) q ≤ 7*ρ := by
  have sc := p.scale
  have big := p.large
  have hd := p.delta
  obtain ⟨a,b⟩ := h
  unfold disp at a b
  have low : ℓ/5 ≤ gp (g • s) (g • x) (g • q) := by rw [gp_iso]; exact p.directions.2
  have hi : ℓ/5-4*ρ ≤ gp (g • s) (g • x) q := by
    unfold gp at low ⊢
    linarith [dist_triangle (g • q) q (g • s),dist_triangle (g • q) q (g • x),dist_comm q (g • q)]
  have init : gp (g • s) s q ≤ 5*ρ := by
    unfold gp
    linarith [p.last,dist_comm s (g • s),dist_triangle q (g • q) (g • s),Y.iso g q s]
  have next : gp s (g • x) q ≤ 6*ρ :=
    (gp_turn p.hyp init (by linarith : 5*ρ+D < gp (g • s) (g • x) q)).trans (by linarith)
  refine ⟨next,?_⟩
  rw [gp_comm]
  exact (gp_turn p.hyp next (by linarith [p.directions.2] : 6*ρ+D < gp s x q)).trans (by linarith)

theorem through (h : Y.Swing ρ ℓ q s g) (v : Y.X)
    (hv : gp (g • y) v (g • x) ≤ 50*ρ) : gp s v q ≤ 50*ρ := by
  have sc := p.scale
  have big := p.large
  have hd := p.delta
  have low : ℓ/5 ≤ gp (g • y) (g • q) (g • x) := by rw [gp_iso]; exact p.directions.1
  have t := gp_turn p.hyp hv (show 50*ρ+D < gp (g • y) (g • q) (g • x) by linarith)
  have d := gp_side v (g • q) (g • x)
  rw [dist_comm (g • q) (g • x),Y.iso] at d
  have a := h.1
  unfold disp at a
  have w : 6*ρ+D < gp (g • x) v q := by
    rw [gp_comm]
    have u := p.span
    unfold gp at d t ⊢
    linarith [dist_triangle (g • q) q v,dist_triangle (g • q) q (g • x),dist_comm q (g • q)]
  exact (gp_turn p.hyp (by rw [gp_comm]; exact (p.turn h).1 :
    gp (g • x) s q ≤ 6*ρ) w).trans (by linarith)

theorem fold (h : Y.Swing ρ ℓ q s g) :
    Panel D ρ ℓ x y (g • x) (g • y) (T ∪ (g • ·) '' T) := by
  obtain ⟨z,hz,dir⟩ := p.start
  refine ⟨p.hyp,p.delta,p.scale,p.large,p.first,(Y.iso g x y).trans p.first,
    ⟨z,Or.inl hz,dir⟩,⟨g • z,Or.inr ⟨z,hz,rfl⟩,by rw [gp_iso]; exact dir⟩,?_⟩
  intro u v hu hv t ht
  rcases ht with ht|⟨a,ha,rfl⟩
  · exact p.read u v hu (p.through h v hv) t ht
  have e := p.read (g⁻¹ • v) (g⁻¹ • u)
    (by rw [← gp_iso g,smul_inv_smul]; exact hv)
    (p.through h.inv _ (by rw [gp_iso]; exact hu)) a ha
  rw [← gp_iso g,smul_inv_smul,smul_inv_smul,gp_comm,
    ← Y.iso g (g⁻¹ • v),smul_inv_smul,← Y.iso g (g⁻¹ • u),smul_inv_smul] at e
  exact ⟨e.1,e.2.2,e.2.1⟩

theorem length (h : Y.Swing ρ ℓ q s g) :
    2*dist x q - 18*ρ ≤ dist x (g • x) ∧ dist x (g • x) ≤ 2*dist x q + 4*ρ := by
  have t := (p.turn h).2
  have a := h.1
  unfold disp at a
  unfold gp at t
  have b := dist_triangle (g • q) q (g • x)
  rw [dist_comm (g • q) q,Y.iso] at b
  have c := dist_triangle q (g • q) (g • x)
  rw [Y.iso] at c
  constructor <;> linarith [dist_comm x q,dist_triangle x q (g • x)]

end Panel
end Engel.Stage
