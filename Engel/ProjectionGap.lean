module

public import Engel.ProjectionMatch

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {γ β : ℝ → X} {D l r : ℝ}

noncomputable def lineGap (γ β : ℝ → X) := sInf (Set.range fun p : ℝ × ℝ => dist (γ p.1) (β p.2))

theorem gap_lower {d : ℝ} (h : ∀ i j, d ≤ dist (γ i) (β j)) : d ≤ lineGap γ β :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨⟨i,j⟩,rfl⟩; exact h i j)

theorem gap_upper (γ β : ℝ → X) (i j : ℝ) : lineGap γ β ≤ dist (γ i) (β j) :=
  csInf_le ⟨0,by rintro _ ⟨p,rfl⟩; exact dist_nonneg⟩ ⟨(i,j),rfl⟩

theorem Span.small (p : Span γ β l r) (hyp : Hyperbolic X D) (hd : 0 < D)
    (a : Line γ) (b : Line β) (far : 10*D < lineGap γ β) : r-l ≤ 200*D := by
  by_contra! long
  obtain ⟨u,h⟩ := p.interior hyp hd a b (s := l+10*D) le_rfl (by linarith)
  linarith [gap_upper γ β (l+10*D) u]

end Engel.Cone

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ β : ℝ → Z.X} {D t B i j l r : ℝ} {a h : Z.G}

theorem shifted_foot (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (axis : Z.AxisLine h β) (st : Z.Stable h t)
    {x : Z.X} {u w : ℝ} (p : Foot β x u) (q : Foot β (h • x) w) :
    |w-(u+t)| ≤ 500*D ∧ dist x (β u) ≤ dist (h • x) (β w) + 200*D := by
  have k := axis_translation hyp hd axis st (-1) w
  rw [zpow_neg,zpow_one,Int.cast_neg,Int.cast_one,neg_one_mul,← sub_eq_add_neg] at k
  have e : dist x (β u) ≤ dist (h • x) (β w) + 200*D := by
    have z := dist_triangle x (h⁻¹ • β w) (β (w-t))
    rw [← Z.iso h x (h⁻¹ • β w),smul_inv_smul] at z
    linarith [p (w-t)]
  have b := axis_translation hyp hd axis st 1 u
  rw [zpow_one,Int.cast_one,one_mul] at b
  refine ⟨?_,e⟩
  linarith [q.excess hyp axis.1 (u+t),dist_triangle (h • x) (h • β u) (β (u+t)),Z.iso h x (β u)]

theorem gap_growth (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (line : Line γ) (axis : Z.AxisLine h β) (st : Z.Stable h t)
    (p : Span γ β i j) (q : Span β γ l r) (low : j-i < t-10^8*D) :
    2*lineGap γ β + t-(j-i)-10^8*D/2 ≤ lineGap γ (fun s => h • γ s) := by
  have b := q.compare p hyp hd axis.1 line
  apply gap_lower
  intro x y
  obtain ⟨u,hu⟩ := axis.1.foot (γ x)
  obtain ⟨v,hv⟩ := axis.1.foot (γ y)
  obtain ⟨w,hw⟩ := axis.1.foot (h • γ y)
  have c := (q.bounds u ⟨x,hu⟩).2
  have d := (q.bounds v ⟨y,hv⟩).1
  obtain ⟨e,f⟩ := shifted_foot hyp hd axis st hv hw
  have z := (abs_le.mp e).1
  have m : t-(r-l)-500*D ≤ |u-w| := by linarith [neg_le_abs (u-w)]
  have n := hu.separation hw hyp hd axis.1 (by linarith)
  linarith [gap_upper γ β x u,gap_upper γ β y v]

theorem axis_span (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (ax : Z.AxisLine a γ) (bx : Z.AxisLine h β) (sa : Z.Stable a t)
    (sh : Z.Stable h t) (long : 1000*D ≤ t) (ne : ¬ Z.elementary a h)
    (bound : Z.DisplacementBound (10*t) B) (nn : 0 ≤ B) :
    ∃ l r, Span γ β l r ∧ r-l ≤ B+1000*D := by
  apply span_exists ax.1
  intro u hu v hv
  by_contra! far
  have both (s : ℝ) (lo : u+5*D ≤ s) (hi : s+5*D ≤ v) :
      Z.disp a (γ s) ≤ 10*t ∧ Z.disp h (γ s) ≤ 10*t := by
    obtain ⟨x,hx⟩ := between_feet hyp hd ax.1 bx.1 hu hv lo hi
    constructor
    · linarith [axis_move hyp hd ax sa (by linarith) s]
    linarith [disp_base_change h (γ s) (β x),axis_move hyp hd bx sh (by linarith) x]
  have e := both (u+5*D) le_rfl (by linarith)
  have f := both (v-5*D) (by linarith) (by linarith)
  have b := bound {a,h} ne (γ (u+5*D)) (γ (v-5*D)) (by
    rintro _ (rfl|k)
    · exact ⟨e.1,f.1⟩
    obtain rfl : _ = h := k
    exact ⟨e.2,f.2⟩)
  rw [ax.1] at b
  linarith [(abs_le.mp b).1]

theorem gap_energy (width : Z.AxisWidth) (ax : Z.AxisLine a γ) (bx : Z.AxisLine h β)
    (ia : ¬IsOfFinOrder a) (ih : ¬IsOfFinOrder h) :
    lineGap γ β ≤ Z.energy a h + 2*10^20 := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (Set.range_nonempty_iff_nonempty.mpr ⟨Z.base⟩)
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := ax.1.nearest x
  obtain ⟨v,hv⟩ := bx.1.nearest x
  linarith [width a ia γ ax x,width h ih β bx x,gap_upper γ β u v,dist_triangle_left (γ u) (β v) x,
    le_max_left (Z.disp a x) (Z.disp h x),le_max_right (Z.disp a x) (Z.disp h x)]

end Engel.Stage
