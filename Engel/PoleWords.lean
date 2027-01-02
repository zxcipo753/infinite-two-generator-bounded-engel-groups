module

public import Engel.Alternating

@[expose] public section

namespace Engel.Factors
variable {C : Type} [Group C] [DecidableEq C]

/-- Start at a prescribed factor, allowing a trivial initial letter
if the reduced spelling starts at the other factor. -/
theorem start_spelling (b : Bool) (w : Star C) :
    ∃ n, ∃ a : ℕ → C, (∀ i, 0 < i → i < n → a i ≠ 1) ∧
      partialProd (fun i => inc (side b i) (a i)) n = w := by
  by_cases ne : w = 1
  · exact ⟨0,fun _ => 1,by intros; omega,ne.symm⟩
  obtain ⟨j,_,_,f,nz,e⟩ := spelling w ne
  by_cases h : j = b
  · subst j; exact ⟨_,f,fun _ _ hi => nz _ hi,e⟩
  have hj : j = !b := by cases j <;> cases b <;> simp_all
  subst j
  let a : ℕ → C := fun n : ℕ => Nat.casesOn n (1:C) f
  refine ⟨len w + 1,a,?_,?_⟩
  · rintro (_|i) h k
    · omega
    exact nz i (by omega)
  rw [partial_head]
  change inc b (1:C) * partialProd (fun i => inc (side (!b) i) (f i)) (len w) = w
  rw [map_one,one_mul,e]

/-- Separate the last vertex rotation from the traversed edges. -/
theorem pole_spelling (b c : Bool) (w : Star C) :
    ∃ n, side b n = c ∧ ∃ (a : ℕ → C) (z : C), (∀ i, 0 < i → i < n → a i ≠ 1) ∧
      partialProd (fun i => inc (side b i) (a i)) n * inc c z = w := by
  obtain ⟨n,a,h,e⟩ := start_spelling b w
  by_cases he : side b n = c
  · exact ⟨n,he,a,1,h,by rw [map_one,mul_one,e]⟩
  cases n with
  | zero =>
    have hc : side b 1 = c := by cases b <;> cases c <;> simp_all [side]
    exact ⟨1,hc,fun _ => 1,1,by intros; omega,by simpa [partialProd] using e⟩
  | succ n =>
    rw [side_next] at he
    have hc : side b n = c := by revert he; cases side b n <;> cases c <;> decide
    refine ⟨n,hc,a,a n,fun i hi hj => h i hi (by omega),?_⟩
    rw [partialProd,hc] at e
    exact e

/-- Shorten on the right to obtain a representative for a vertex. -/
theorem trim_pole (b : Bool) (w : Star C) :
    ∃ v : Star C, first v⁻¹ ≠ some b ∧ ∃ a : C, w = v * inc b a := by
  by_cases h : first w⁻¹ = some b
  · rcases split_first w⁻¹ with e|⟨i,a,y,_,t,e,f,_⟩
    · rw [e,first,word_one] at h; contradiction
    have hb := Option.some.inj (f.symm.trans h)
    subst i
    exact ⟨y⁻¹,by rwa [inv_inv],a⁻¹,by rw [map_inv,← mul_inv_rev,← e,inv_inv]⟩
  exact ⟨w,h,1,by rw [map_one,mul_one]⟩

theorem pole_unique {s t : Star C} {b : Bool}
    (hs : first s⁻¹ ≠ some b) (ht : first t⁻¹ ≠ some b) (z : C)
    (e : s * inc b z = t) : s = t := by
  by_cases hz : z = 1
  · simpa [hz] using e
  apply False.elim
  apply ht
  rw [← e,mul_inv_rev,← map_inv]
  exact (prefix_len (inv_ne_one.mpr hz) hs).2

end Engel.Factors
