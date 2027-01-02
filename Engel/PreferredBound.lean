module

public import Engel.Preferred

@[expose] public section

namespace Engel
variable {X : Type} [MetricSpace X] {x y z p q : X} {s t r : ℝ}

namespace Preferred
variable (A : Preferred X)

theorem avoid (h : gp x y p ≤ 4000) (l : dist x y ≤ dist x q-4200) (e : dist q p ≤ 100) :
    False := by
  unfold gp at *
  linarith [dist_triangle x q p,dist_triangle x p q,dist_comm p q,dist_comm x p,
    dist_triangle p y x,dist_comm y x]

theorem improve (m : p ∈ A.H x y) (sz : dist x y ≤ t+100)
    (ind : ∀ x y p, dist x y ≤ t → p ∈ A.H x y → gp x y p ≤ 4000) :
    gp x y p ≤ 4000 := by
  by_cases small : dist x y ≤ 10000
  · have a := A.crude 27 (by norm_num; linarith : dist x y ≤ ((2:ℝ)^27+1)/10000) m
    norm_num at a; linarith
  have k := A.step m (by linarith : dist x y ≤ 2*t-1/10000) ind
  have ex (x y : X) (m : p ∈ A.H x y) (sz : dist x y ≤ t+100) (k : gp x y p ≤ 4051)
      :
      ∃ z q, dist p q ≤ 50 ∧ q ∈ A.H z y ∧ dist z y ≤ dist x y-dist x p+4201 ∧
        dist x z + dist z y ≤ dist x y+1 ∧ dist p y-4200 ≤ dist z y := by
    by_cases a : dist x p ≤ 4200
    · exact ⟨x,p,by rw [dist_self]; norm_num,m,by linarith,by rw [dist_self]; linarith,by linarith [dist_triangle p x y,dist_comm x p]⟩
    unfold gp at k
    obtain ⟨z,l,u⟩ := A.cut x y (dist x p-4200) 1 (by linarith)
      (by linarith [dist_triangle p y x,dist_comm x p,dist_comm y x]) (by norm_num)
    obtain ⟨q,e,f|f⟩ := A.split m z
    · exact (avoid (ind x z q (by linarith [dist_triangle p y x,dist_comm x p,dist_comm y x]) f)
        l (by linarith)).elim
    exact ⟨z,q,e,f,by linarith,by linarith,by linarith [dist_triangle x z y,dist_comm x p]⟩
  obtain ⟨a,v,e,i,l,j,h⟩ := ex x y m sz (by linarith)
  have finish (b w) (r : w ∈ A.H a b) (d : dist v w ≤ 50)
      (len : dist a b ≤ 9000) (bt : dist a b + dist b y ≤ dist a y+1) : gp x y p ≤ 4000 := by
    have c := A.crude 27 (by norm_num; linarith : dist a b ≤ ((2:ℝ)^27+1)/10000) r
    norm_num at c
    linarith [inherit_right (inherit_left c d bt) e j]
  have z : dist a y ≤ dist p y + 4201 := by
    linarith [dist_triangle x p y]
  by_cases ne : dist p y ≤ 4200
  · exact finish y v i (by rw [dist_self]; norm_num) (by linarith)
      (by rw [dist_self]; linarith)
  obtain ⟨b,w,u⟩ := A.cut y a (dist p y-4200) 1 (by linarith)
    (by linarith [dist_comm a y]) (by norm_num)
  rw [dist_comm b a,dist_comm y a] at u
  rw [dist_comm y b] at w
  unfold gp at k
  obtain ⟨q,d,r|r⟩ := A.split i b
  · exact finish b q r d (by linarith) (by linarith)
  have s := ind b y q (by linarith [dist_triangle p x y,dist_comm x p]) r
  rw [gp_comm] at s
  exact (avoid (q := p) s (by linarith [dist_comm b y,dist_comm p y])
    (by linarith [dist_triangle p v q])).elim

end Preferred
end Engel
