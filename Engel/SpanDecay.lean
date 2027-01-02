module

public import Engel.ProjectionOrder

@[expose] public section

namespace Engel.Stage
open Cone
variable {Z : Stage} {γ β : ℝ → Z.X} {D t i j l r m n : ℝ} {h : Z.G}

theorem move_line (h : Z.G) (a : Line γ) : Line (fun s => h • γ s) :=
  fun s u => (Z.iso h _ _).trans (a s u)

theorem mate_feet (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (axis : Z.AxisLine h β) (st : Z.Stable h t)
    {x y : Z.X} {u v : ℝ} (p : Foot β x u) (q : Foot β y v)
    (mate : dist x (h • y) ≤ 4*D) : |u-(v+t)| ≤ 514*D := by
  obtain ⟨w,hw⟩ := axis.1.foot (h • y)
  have e := p.lipschitz hw hyp hd axis.1
  linarith [abs_sub_le u w (v+t),(shifted_foot hyp hd axis st q hw).1]

theorem overlap_upper (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (a : Line γ) (axis : Z.AxisLine h β) (st : Z.Stable h t)
    (long : 2000*D ≤ t) (q : Span β γ l r) (high : t+2000*D ≤ r-l)
    (next : Span γ (fun s => h • γ s) m n) :
    n-m ≤ r-l-t+3000*D := by
  by_cases small : n-m ≤ 20*D
  · linarith
  have near (s : ℝ) (lo : m+10*D ≤ s) (hi : s+10*D ≤ n) :
      ∃ u, l+t-514*D ≤ u ∧ u ≤ r ∧ dist (γ s) (β u) ≤ 740*D := by
    obtain ⟨z,hz⟩ := next.interior hyp hd a (move_line h a) lo hi
    obtain ⟨u,hu⟩ := axis.1.foot (γ s)
    obtain ⟨v,hv⟩ := axis.1.foot (γ z)
    obtain ⟨e,f⟩ := abs_le.mp (mate_feet hyp hd axis st hu hv hz)
    have lu := (q.bounds u ⟨s,hu⟩).2
    have lv := (q.bounds v ⟨z,hv⟩).1
    refine ⟨u,by linarith,lu,?_⟩
    by_cases right : u+30*D ≤ r
    · linarith [q.deep hyp hd a axis.1 hu (by linarith) right]
    have c := q.deep hyp hd a axis.1 hv (by linarith) (by linarith)
    have d := axis_translation hyp hd axis st 1 v
    rw [zpow_one,Int.cast_one,one_mul] at d
    have b := dist_triangle (h • γ z) (h • β v) (β (v+t))
    rw [Z.iso] at b
    have g := dist_triangle_right (γ s) (β u) (β (v+t))
    rw [axis.1] at g
    change dist (γ s) (h • γ z) ≤ _ at hz
    linarith [dist_triangle (γ s) (h • γ z) (β (v+t)),abs_le.mpr ⟨e,f⟩]
  obtain ⟨u,lu,ru,du⟩ := near (m+10*D) le_rfl (by linarith)
  obtain ⟨v,lv,rv,dv⟩ := near (n-10*D) (by linarith) (by linarith)
  have g := dist_triangle_right (γ (m+10*D)) (γ (n-10*D)) (β v)
  have b := dist_triangle (γ (m+10*D)) (β u) (β v)
  rw [a] at g
  rw [axis.1] at b
  have e : |u-v| ≤ r-l-t+514*D := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [neg_le_abs (m+10*D-(n-10*D))]

theorem overlap_lower (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (a : Line γ) (axis : Z.AxisLine h β) (st : Z.Stable h t)
    (long : 0 ≤ t) (q : Span β γ l r) (high : t+20*D ≤ r-l)
    (next : Span γ (fun s => h • γ s) m n) :
    r-l-t-1000*D ≤ n-m := by
  have near (s : ℝ) (lo : l+t+10*D ≤ s) (hi : s+10*D ≤ r) :
      ∃ u, m ≤ u ∧ u ≤ n ∧ dist (β s) (γ u) ≤ 412*D := by
    obtain ⟨x,hx⟩ := q.interior hyp hd axis.1 a (s := s) (by linarith) hi
    obtain ⟨y,hy⟩ := q.interior hyp hd axis.1 a (s := s-t) (by linarith) (by linarith)
    obtain ⟨u,hu⟩ := a.foot (h • γ y)
    have d := axis_translation hyp hd axis st 1 (s-t)
    rw [zpow_one,Int.cast_one,one_mul,sub_add_cancel,dist_comm] at d
    have k := dist_triangle (β s) (h • β (s-t)) (h • γ y)
    rw [Z.iso] at k
    have b := next.bounds u ⟨y,hu⟩
    refine ⟨u,b.1,b.2,?_⟩
    linarith [dist_triangle_left (h • γ y) (γ x) (β s), dist_comm (β s) (h • γ y),hu x,
      dist_triangle (β s) (h • γ y) (γ u)]
  obtain ⟨u,lu,ru,du⟩ := near (l+t+10*D) le_rfl (by linarith)
  obtain ⟨v,lv,rv,dv⟩ := near (r-10*D) (by linarith) (by linarith)
  have g := dist_triangle_right (β (l+t+10*D)) (β (r-10*D)) (γ v)
  have b := dist_triangle (β (l+t+10*D)) (γ u) (γ v)
  rw [axis.1] at g
  rw [a] at b
  have e : |u-v| ≤ n-m := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [neg_le_abs (l+t+10*D-(r-10*D))]

theorem span_decay (hyp : Hyperbolic Z.X D) (hd : 0 < D)
    (a : Line γ) (axis : Z.AxisLine h β) (st : Z.Stable h t)
    (long : 2000*D ≤ t) (p : Span γ β i j) (q : Span β γ l r)
    (high : t+10^8*D < j-i) (next : Span γ (fun s => h • γ s) m n) :
    |(n-m)-(j-i-t)| ≤ 10^8*D/2 := by
  have x := p.compare q hyp hd a axis.1
  have y := q.compare p hyp hd axis.1 a
  have u := overlap_upper hyp hd a axis st long q (by linarith) next
  have v := overlap_lower hyp hd a axis st (by linarith) q (by linarith) next
  rw [abs_le]; constructor <;> linarith

end Engel.Stage
