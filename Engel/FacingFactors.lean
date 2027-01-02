module

public import Engel.PairSpectrum

@[expose] public section

namespace Engel.Factors
variable {C : Type} [CommGroup C] [DecidableEq C]
    {a b : C} {i j : Bool} {s t : Star C}

omit [DecidableEq C] in
theorem inc_commutes (i : Bool) (a b : C) : Commute (inc i a) (inc i b) := by
  change inc i a * inc i b = inc i b * inc i a
  rw [← map_mul,← map_mul,mul_comm]

/-- Choose a shortest connecting word between two factor conjugates.
Changing its initial or final representative does not change the
corresponding rotation. -/
theorem facing (hs : IsConj s (inc i a)) (ht : IsConj t (inc j b)) :
    ∃ q w : Star C, q*s*q⁻¹ = inc i a ∧ q*t*q⁻¹ = w*inc j b*w⁻¹ ∧
      first w ≠ some i ∧ first w⁻¹ ≠ some j := by
  classical
  let T (n : ℕ) := ∃ q w : Star C, len w = n ∧ q*s*q⁻¹ = inc i a ∧ q*t*q⁻¹ = w*inc j b*w⁻¹
  have ex : ∃ n, T n := by
    obtain ⟨g,h⟩ := isConj_iff.mp hs
    obtain ⟨k,e⟩ := isConj_iff.mp ht
    exact ⟨_,g,g*k⁻¹,rfl,h,by rw [← e]; group⟩
  obtain ⟨q,w,hw,l,r⟩ := Nat.find_spec ex
  refine ⟨q,w,l,r,?_,?_⟩
  · intro bad
    rcases split_first w with e|⟨k,c,v,_,_,e,f,sz⟩
    · rw [e,first,word_one] at bad; contradiction
    have eq := Option.some.inj (f.symm.trans bad)
    subst k
    apply Nat.find_min ex (m := len v) (by omega)
    refine ⟨(inc i c)⁻¹*q,v,rfl,?_,?_⟩
    · rw [mul_inv_rev,inv_inv,mul_assoc _ q,mul_assoc,← mul_assoc (q*s),l,
        (inc_commutes i a c).eq,inv_mul_cancel_left]
    rw [mul_inv_rev,inv_inv,mul_assoc _ q,mul_assoc,← mul_assoc (q*t),r,e]
    group
  intro bad
  rcases split_first w⁻¹ with e|⟨k,c,v,_,_,e,f,sz⟩
  · rw [e,first,word_one] at bad; contradiction
  have eq := Option.some.inj (f.symm.trans bad)
  subst k
  rw [len_inv] at sz
  apply Nat.find_min ex (m := len v⁻¹) (by rw [len_inv]; omega)
  refine ⟨q,v⁻¹,rfl,l,?_⟩
  rw [r,show w = v⁻¹ * (inc j c)⁻¹ by rw [← mul_inv_rev,← e,inv_inv]]
  have hc : (inc j c)⁻¹ * inc j b * inc j c = inc j b := by
    rw [mul_assoc,(inc_commutes j b c).eq,inv_mul_cancel_left]
  calc
    _ = v⁻¹ * ((inc j c)⁻¹ * inc j b * inc j c) * (v⁻¹)⁻¹ := by group
    _ = _ := by rw [hc]

theorem facing_length (ha : a ≠ 1) (hb : b ≠ 1) {w : Star C}
    (ne : w ≠ 1) (left : first w ≠ some i) (right : first w⁻¹ ≠ some j) :
    CyclicWord (inc i a * (w*inc j b*w⁻¹)) ∧ len (inc i a * (w*inc j b*w⁻¹)) = 2*len w+2 := by
  have cut : first w⁻¹ ≠ first (inc j b * w⁻¹) := by
    rw [(prefix_len hb right).2]; exact right
  have sep := separated cut
  have firstW : first (w*inc j b*w⁻¹) = first w := by rw [mul_assoc]; exact sep.2 ne
  have invW : first (w*inc j b*w⁻¹)⁻¹ = first w := by
    rw [mul_inv_rev,inv_inv,mul_inv_rev,← map_inv]
    exact (separated (x := w) (y := inc j b⁻¹*w⁻¹)
      (by rw [(prefix_len (inv_ne_one.mpr hb) right).2]; exact right)).2 ne
  have lenW : len (w*inc j b*w⁻¹) = 2*len w+1 := by
    rw [mul_assoc,sep.1,(prefix_len hb right).1,len_inv]; omega
  have nonzero : w*inc j b*w⁻¹ ≠ 1 := by intro e; rw [e,len_one] at lenW; omega
  have h : first (w*inc j b*w⁻¹) ≠ some i := by rwa [firstW]
  have k := prefix_len ha h
  have e := k.1
  rw [lenW] at e
  refine ⟨⟨by omega,?_⟩,by omega⟩
  rw [k.2,last_tail ha h nonzero,invW]
  exact Ne.symm left

end Engel.Factors
