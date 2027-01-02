module

public import Engel.ProjectionInterval

@[expose] public section

namespace Engel.Cone
variable {X : Type} [MetricSpace X] {γ β : ℝ → X} {D l r i j : ℝ}

theorem Span.mate (p : Span γ β l r) (hyp : Hyperbolic X D) (hd : 0 < D)
    (a : Line γ) (b : Line β) (long : 20*D ≤ r-l) {s : ℝ} (hs : l ≤ s) (ht : s ≤ r) :
    ∃ u, dist (γ s) (β u) ≤ 14*D := by
  let z := min (max (l+10*D) s) (r-10*D)
  have lo : l+10*D ≤ z := le_min (le_max_left _ _) (by linarith)
  have hi : z+10*D ≤ r := le_sub_iff_add_le.mp (min_le_right _ _)
  obtain ⟨u,hu⟩ := p.interior hyp hd a b lo hi
  have e : |s-z| ≤ 10*D := by
    have f : z ≤ s+10*D := (min_le_left _ _).trans (max_le (by linarith) (by linarith))
    have g : s-10*D ≤ z := le_min ((by linarith : s-10*D ≤ s).trans (le_max_right _ _)) (by linarith)
    rw [abs_le]; constructor <;> linarith
  refine ⟨u,(dist_triangle _ (γ z) _).trans ?_⟩
  rw [a]; linarith

theorem Span.compare (p : Span γ β l r) (q : Span β γ i j)
    (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) (b : Line β) :
    r-l ≤ j-i+50*D := by
  by_cases long : 20*D ≤ r-l
  · obtain ⟨u,hu⟩ := b.foot (γ l)
    obtain ⟨v,hv⟩ := b.foot (γ r)
    obtain ⟨x,hx⟩ := p.mate hyp hd a b long le_rfl (p.ordered a)
    obtain ⟨y,hy⟩ := p.mate hyp hd a b long (p.ordered a) le_rfl
    have e := q.bounds u ⟨l,hu⟩
    have f := q.bounds v ⟨r,hv⟩
    have len : dist (β u) (β v) ≤ j-i := by rw [b,abs_le]; constructor <;> linarith
    have d := dist_triangle (γ l) (β u) (γ r)
    rw [a,abs_of_nonpos (sub_nonpos.mpr (p.ordered a))] at d
    linarith [hu x,hv y,dist_triangle (β u) (β v) (γ r),dist_comm (β v) (γ r)]
  linarith [q.ordered b]

theorem Span.difference (p : Span γ β l r) (q : Span β γ i j)
    (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) (b : Line β) :
    |(r-l)-(j-i)| ≤ 1000*D := by
  rw [abs_le]
  constructor <;> linarith [p.compare q hyp hd a b,q.compare p hyp hd b a]

theorem matched_chords (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) (b : Line β)
    {v : ℝ} {σ : ℤ} (unit : σ = 1 ∨ σ = -1)
    (left : dist (γ (v-σ*(r-l))) (β l) ≤ 200*D) (right : dist (γ v) (β r) ≤ 200*D)
    (u : ℝ) (hu : 0 ≤ u) (endpt : u ≤ r-l) :
    dist (γ (v-σ*u)) (β (r-u)) ≤ 10000*D := by
  let w := v-(σ:ℝ)*u
  let z := v-(σ:ℝ)*(r-l)
  have sig : |(σ:ℝ)| = 1 := by rcases unit with rfl|rfl <;> norm_num
  have x : dist (γ w) (γ v) = u := by
    unfold w
    rw [a,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,sig,one_mul,abs_of_nonneg hu]
  have y : dist (γ w) (γ z) = r-l-u := by
    rw [a,show w-z = (σ:ℝ)*(r-l-u) by unfold w z; ring,abs_mul,sig,one_mul,
      abs_of_nonneg (by linarith)]
  have e : dist (β (r-u)) (β r) = u := by
    rw [b,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg hu]
  have f : dist (β (r-u)) (β l) = r-l-u := by rw [b,abs_of_nonneg (by linarith)]; ring
  have h := cross_distance hyp (γ w) (β (r-u)) (γ v) (γ z)
  have len : dist (γ v) (γ z) = r-l := by
    unfold z
    rw [a,sub_sub_cancel,abs_mul,sig,one_mul,abs_of_nonneg (by linarith)]
  have c := max_le
    (show dist (γ w) (γ v) + dist (β (r-u)) (γ z) ≤ r-l+200*D by
      change dist (γ z) (β l) ≤ _ at left
      linarith [dist_triangle_right (β (r-u)) (γ z) (β l)])
    (show dist (γ w) (γ z) + dist (β (r-u)) (γ v) ≤ r-l+200*D by
      linarith [dist_triangle_right (β (r-u)) (γ v) (β r)])
  change dist (γ w) _ ≤ _
  linarith

/-- Equation (23), with an endpoint chosen by the order of the two
projections. The estimate includes both untrimmed endpoints. -/
theorem Span.matching (p : Span γ β i j) (q : Span β γ l r)
    (hyp : Hyperbolic X D) (hd : 0 < D) (a : Line γ) (b : Line β) (long : 10000*D < j-i) :
    ∃ (σ : ℤ) (v : ℝ), ((σ = 1 ∧ v = j) ∨ (σ = -1 ∧ v = i)) ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ r-l → dist (γ (v-σ*u)) (β (r-u)) ≤ 10000*D := by
  have h := p.compare q hyp hd a b
  have k := q.compare p hyp hd b a
  have len : 20*D ≤ r-l := by linarith
  obtain ⟨u,hu⟩ := a.foot (β l)
  obtain ⟨v,hv⟩ := a.foot (β r)
  obtain ⟨x,hx⟩ := q.mate hyp hd b a len le_rfl (q.ordered b)
  obtain ⟨y,hy⟩ := q.mate hyp hd b a len (q.ordered b) le_rfl
  have left := (hu x).trans hx
  have right := (hv y).trans hy
  have m := p.bounds u ⟨l,hu⟩
  have n := p.bounds v ⟨r,hv⟩
  have gap : r-l ≤ |u-v|+28*D := by
    have e := dist_triangle (β l) (γ u) (β r)
    rw [b,abs_of_nonpos (sub_nonpos.mpr (q.ordered b))] at e
    rw [← a u v]
    linarith [dist_triangle (γ u) (γ v) (β r),dist_comm (β r) (γ v)]
  rcases le_total u v with before|after
  · rw [abs_of_nonpos (sub_nonpos.mpr before)] at gap
    refine ⟨1,j,Or.inl ⟨rfl,rfl⟩,matched_chords hyp hd a b (Or.inl rfl) ?_ ?_⟩
    · apply (dist_triangle_right _ _ (γ u)).trans
      rw [a,Int.cast_one,one_mul]
      exact (add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩ :
        |j-(r-l)-u| ≤ 180*D) left).trans (by linarith)
    apply (dist_triangle_right _ _ (γ v)).trans
    rw [a,abs_of_nonneg (sub_nonneg.mpr n.2)]; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr after)] at gap
  refine ⟨-1,i,Or.inr ⟨rfl,rfl⟩,matched_chords hyp hd a b (Or.inr rfl) ?_ ?_⟩
  · apply (dist_triangle_right _ _ (γ u)).trans
    rw [a,Int.cast_neg,Int.cast_one,neg_one_mul,sub_neg_eq_add]
    exact (add_le_add (abs_le.mpr ⟨by linarith,by linarith⟩ :
      |i+(r-l)-u| ≤ 180*D) left).trans (by linarith)
  apply (dist_triangle_right _ _ (γ v)).trans
  rw [a,abs_of_nonpos (sub_nonpos.mpr n.1)]; linarith

end Engel.Cone
