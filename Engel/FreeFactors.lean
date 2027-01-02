module

public import Engel.History
public import Mathlib.GroupTheory.CoprodI

@[expose] public section

/-! Finite subgroups of a free product. Work with the unique normal
forms in Mathlib. In a finite subgroup choose a longest reduced word.
An element starting in another factor would give a longer difference.
Words of length at least two even share the first letter. -/
namespace Engel.Factors
open Monoid Monoid.CoprodI Subgroup

variable {C : Type} [Group C] [DecidableEq C]

abbrev Star (C : Type) [Group C] := CoprodI (fun _ : Bool => C)
def inc (i : Bool) : C →* Star C := of (M := fun _ : Bool => C) (i := i)
def word (x : Star C) := Word.equiv x
def len (x : Star C) := (word x).toList.length
def first (x : Star C) := (word x).fstIdx

theorem prod_word (x : Star C) : (word x).prod = x := Word.equiv.symm_apply_apply x
theorem word_prod (w : Word (fun _ : Bool => C)) : word w.prod = w :=
  Word.equiv.apply_symm_apply w
theorem word_one : word (1 : Star C) = Word.empty :=
  (congrArg word Word.prod_empty.symm).trans (word_prod _)
theorem len_one : len (1 : Star C) = 0 := by rw [len,word_one]; rfl

theorem split_first (x : Star C) : x = 1 ∨
    ∃ (i : Bool) (a : C) (y : Star C), a ≠ 1 ∧ first y ≠ some i ∧
      x = inc i a * y ∧ first x = some i ∧ len x = len y + 1 := by
  rw [← prod_word x]
  generalize word x = w
  induction w using Word.consRecOn with
  | empty => exact Or.inl Word.prod_empty
  | cons i a w h k _ =>
    right
    refine ⟨i,a,w.prod,k,?_,Word.prod_cons i a w k h,?_,?_⟩
    · rwa [first,word_prod]
    · rw [first,word_prod,Word.fstIdx_cons]
    rw [len,len,word_prod,word_prod]; rfl

theorem prefix_len {i : Bool} {a : C} {y : Star C} (ha : a ≠ 1) (h : first y ≠ some i) :
    len (inc i a * y) = len y + 1 ∧ first (inc i a * y) = some i := by
  change (word y).fstIdx ≠ some i at h
  have e : word (inc i a * y) = Word.cons a (word y) h ha := by
    rw [← word_prod (Word.cons _ _ h ha),Word.prod_cons,prod_word]
    rfl
  rw [len,first,e]
  exact ⟨rfl,Word.fstIdx_cons _ _ _ _⟩

theorem prefix_bound {i : Bool} (a : C) {y : Star C} (h : first y = some i) :
    len (inc i a * y) ≤ len y := by
  rcases split_first y with rfl | ⟨j,b,z,_,hz,rfl,hj,e⟩
  · rw [first,word_one] at h; contradiction
  obtain rfl := Option.some.inj (h.symm.trans hj)
  rw [← mul_assoc,← map_mul]
  by_cases he : a*b = 1
  · rw [he,map_one,one_mul]; omega
  rw [(prefix_len he hz).1,e]

theorem ne_repr {x : Star C} (hx : x ≠ 1) :
    ∃ (i j : Bool) (w : NeWord (fun _ : Bool => C) i j), w.prod = x := by
  have h : word x ≠ Word.empty := by
    intro e; apply hx; rw [← prod_word x,e,Word.prod_empty]
  obtain ⟨i,j,w,hw⟩ := NeWord.of_word _ h
  exact ⟨i,j,w,(congrArg Word.prod hw).trans (prod_word x)⟩

variable {i j : Bool}

theorem nw_len (w : NeWord (fun _ : Bool => C) i j) : len w.prod = w.toList.length := by
  change (word w.toWord.prod).toList.length = _
  rw [word_prod]; rfl

theorem nw_first (w : NeWord (fun _ : Bool => C) i j) : first w.prod = some i := by
  change (word w.toWord.prod).fstIdx = _
  rw [word_prod]
  change w.toList.head?.map Sigma.fst = _
  rw [NeWord.toList_head?]; rfl

omit [DecidableEq C] in
theorem nw_inv (w : NeWord (fun _ : Bool => C) i j) : w.inv.toList.length = w.toList.length := by
  induction w with
  | singleton => rfl
  | append u h v ihu ihv =>
    simp only [NeWord.inv,NeWord.toList,List.length_append,ihu,ihv,Nat.add_comm]

theorem len_inv (x : Star C) : len x⁻¹ = len x := by
  by_cases h : x = 1
  · rw [h,inv_one]
  obtain ⟨_,_,w,rfl⟩ := ne_repr h
  rw [← NeWord.inv_prod,nw_len,nw_len,nw_inv]

theorem separated {x y : Star C} (hx : first x⁻¹ ≠ first y) :
    len (x*y) = len x + len y ∧ (x ≠ 1 → first (x*y) = first x) := by
  by_cases ex : x = 1
  · simp [ex,len_one]
  by_cases ey : y = 1
  · simp [ey,len_one]
  obtain ⟨a,b,u,rfl⟩ := ne_repr ex
  obtain ⟨d,e,v,rfl⟩ := ne_repr ey
  rw [← NeWord.inv_prod,nw_first,nw_first] at hx
  have h : b ≠ d := fun he => hx (congrArg some he)
  rw [← NeWord.append_prod (hne := h),nw_len,nw_len,nw_len,nw_first,nw_first]
  simp [NeWord.toList]

theorem shorter {x y : Star C} {a : C} (hx : first x ≠ some i)
    (hy : first y = some i) (long : 1 < len y)
    (bound : len ((inc i a * x)⁻¹ * y) ≤ len x + 1) :
    len (inc i a⁻¹ * y) + 1 = len y ∧ first (inc i a⁻¹ * y) ≠ some i := by
  rcases split_first y with rfl | ⟨j,b,z,_,hz,rfl,hj,e⟩
  · rw [len_one] at long; omega
  obtain rfl := Option.some.inj (hy.symm.trans hj)
  rw [← mul_assoc,← map_mul]
  by_cases h : a⁻¹*b = 1
  · rw [h,map_one,one_mul]
    exact ⟨e.symm,hz⟩
  obtain ⟨hl,hf⟩ := prefix_len h hz
  rw [mul_inv_rev,mul_assoc,← map_inv,← mul_assoc (inc i a⁻¹),← map_mul] at bound
  have sep : first (x⁻¹)⁻¹ ≠ first (inc i (a⁻¹*b)*z) := by rwa [inv_inv,hf]
  rw [(separated sep).1,len_inv] at bound
  omega

theorem peel {a : C} (ha : a ≠ 1) {y : Star C} (hy : 1 < len y)
    (left : len (inc i a⁻¹ * y) + 1 = len y ∧ first (inc i a⁻¹ * y) ≠ some i)
    (right : len (inc i a⁻¹ * y⁻¹) + 1 = len y⁻¹) :
    len (inc i a⁻¹ * y * inc i a) < len y := by
  let z := inc i a⁻¹ * y
  have hlen : len z + 1 = len y := left.1
  have hz : z ≠ 1 := by intro h; rw [h,len_one] at hlen; omega
  by_cases h : first z⁻¹ = some i
  · have e := prefix_bound a⁻¹ h
    rw [map_inv,← mul_inv_rev,len_inv,len_inv] at e
    change len (z * inc i a) < len y
    omega
  have hf : first (inc i a) = some i := by
    have h₁ := prefix_len (i := i) (y := (1 : Star C)) ha (by rw [first,word_one]; exact nofun)
    simpa only [mul_one] using h₁.2
  obtain ⟨he,hs⟩ := separated (show first z⁻¹ ≠ first (inc i a) by rwa [hf])
  have hm := prefix_len (i := i) (y := z * inc i a) ha (by rw [hs hz]; exact left.2)
  have eq : inc i a * (z * inc i a) = y * inc i a := by
    unfold z; rw [map_inv,← mul_assoc,mul_inv_cancel_left]
  rw [eq] at hm
  rw [map_inv,← mul_inv_rev,len_inv,len_inv] at right
  omega
theorem len_zero {x : Star C} (h : len x = 0) : x = 1 := by
  rcases split_first x with he | ⟨_,_,_,_,_,_,_,e⟩
  · exact he
  omega

theorem bounded (m : ℕ) (F : Subgroup (Star C)) (bound : ∀ x ∈ F, len x ≤ m) :
    ∃ (g : Star C) (i : Bool), ∀ x ∈ F, g*x*g⁻¹ ∈ (inc i).range := by
  induction m generalizing F with
  | zero =>
    exact ⟨1,false,fun x hx => by rw [len_zero (Nat.eq_zero_of_le_zero (bound _ hx))]; simp⟩
  | succ m ih =>
    by_cases max : ∃ x ∈ F, len x = m+1
    case neg =>
      apply ih
      intro x hx
      exact Nat.le_of_lt_succ (lt_of_le_of_ne (bound _ hx) (fun e => max ⟨x,hx,e⟩))
    obtain ⟨x,hx,he⟩ := max
    rcases split_first x with rfl | ⟨i,a,z,ha,hz,rfl,hf,hl⟩
    · rw [len_one] at he; omega
    have same (y : Star C) (hy : y ∈ F) (hne : y ≠ 1) : first y = some i := by
      by_contra h
      have sep : first ((inc i a * z)⁻¹)⁻¹ ≠ first y := by rw [inv_inv,hf]; exact Ne.symm h
      have hb := bound _ (F.mul_mem (F.inv_mem hx) hy)
      rw [(separated sep).1,len_inv] at hb
      exact hne (len_zero (by omega))
    have single (y : Star C) (hy : y ∈ F) (h : len y ≤ 1) : y ∈ (inc i).range := by
      by_cases hne : y = 1
      · rw [hne]; exact one_mem _
      have e := same y hy hne
      obtain ⟨j,b,v,_,_,rfl,hj,hh⟩ := (split_first y).resolve_left hne
      obtain rfl := Option.some.inj (e.symm.trans hj)
      exact ⟨b,by rw [len_zero (show len v = 0 by omega),mul_one]⟩
    by_cases hm : m = 0
    · exact ⟨1,i,fun y hy => by simpa using single y hy (by simpa [hm] using bound y hy)⟩
    have shorten (y : Star C) (hy : y ∈ F) (h : 1 < len y) :=
      shorter (a := a) hz (same y hy (by rintro rfl; rw [len_one] at h; omega)) h
        ((bound _ (F.mul_mem (F.inv_mem hx) hy)).trans (by omega))
    let t := inc i a⁻¹
    have drop : ∀ w ∈ F.map (MulAut.conj t).toMonoidHom, len w ≤ m := by
      rintro _ ⟨y,hy,rfl⟩
      change len (inc i a⁻¹ * y * (inc i a⁻¹)⁻¹) ≤ m
      rw [← map_inv,inv_inv]
      by_cases h : 1 < len y
      · have hi := shorten y⁻¹ (F.inv_mem hy) (by rwa [len_inv])
        exact Nat.le_of_lt_succ ((peel ha h (shorten y hy h) hi.1).trans_le (bound _ hy))
      obtain ⟨b,rfl⟩ := single y hy (by omega)
      rw [← map_mul,← map_mul]
      by_cases e : a⁻¹*b*a = 1
      · rw [e,map_one,len_one]; omega
      have hh := (prefix_len (y := (1 : Star C)) (i := i) e (by rw [first,word_one]; exact nofun)).1
      rw [mul_one,len_one] at hh
      omega
    obtain ⟨g,j,hg⟩ := ih _ drop
    refine ⟨g*t,j,fun y hy => ?_⟩
    have h := hg _ (mem_map_of_mem _ hy)
    change g * (t * y * t⁻¹) * g⁻¹ ∈ _ at h
    rw [show g*t*y*(g*t)⁻¹ = g*(t*y*t⁻¹)*g⁻¹ by group]
    exact h

omit [DecidableEq C] in
theorem finite_factor (F : Subgroup (Star C)) [Finite F] :
    ∃ (g : Star C) (i : Bool), ∀ x ∈ F, g*x*g⁻¹ ∈ (inc i).range := by
  classical
  obtain ⟨m,hm⟩ := (Set.finite_range (fun x : F => len x.val)).bddAbove
  exact bounded m F fun x hx => hm (Set.mem_range_self (⟨x,hx⟩ : F))

end Engel.Factors
