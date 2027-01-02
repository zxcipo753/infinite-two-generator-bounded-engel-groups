module

public import Engel.Letters

@[expose] public section

/-! Addresses of vertices in the fully expanded reflected word.
A depth-n address chooses one of the two halves n times. A true bit
chooses the reversed half, read in its own forward coordinates. Each
last block is b a b⁻¹. Its four vertices have labels LS, RS, RD, LD. -/
namespace Engel
open Subgroup
variable {G P : Type} [Group G] [Group P] {c p : ℕ}

def right (x g : G) := g⁻¹ * x * g

def startAt (a b t : G) : (n : ℕ) → (Fin n → Bool) → G
  | 0, _ => t
  | n+1, d => startAt a b (if d 0 then right t (W a b (n+2)) else t) n (Fin.tail d)

abbrev Position (n : ℕ) := (Fin n → Bool) × Bool × Bool

def pos (a b t : G) (n : ℕ) (i : Position n) : G :=
  let s := startAt a b t n i.1
  match i.2 with
  | (false,false) => s
  | (true,false) => right s b
  | (true,true) => right (right s b) a
  | (false,true) => right (right (right s b) a) b⁻¹

def classes (n : ℕ) : Set (Set (Position n)) :=
  Set.range (fun u : Bool × Bool => {i | i.2 = u})

def edges (a b t : G) (n : ℕ) (l : Bool) (i j : Position n) : Prop :=
  right (pos a b t n i) (if l then b else a) = pos a b t n j

theorem b_edge (a b t : G) (n : ℕ) (d : Fin n → Bool) (v : Bool) :
    edges a b t n true (d,false,v) (d,true,v) := by
  cases v
  · rfl
  · simp only [edges,pos, right,ite_true]
    group

theorem four_cover (a b t : G) (n : ℕ) : Cover (edges a b t n) (classes n) where
  covers i := ⟨_,⟨i.2,rfl⟩,rfl⟩
  sides := by
    rintro l _ ⟨⟨u,v⟩,rfl⟩
    cases l with
    | true =>
      cases u
      · refine ⟨_,Or.inl rfl,Or.inl ?_⟩
        rintro ⟨d,w⟩ (e : w = _)
        subst w
        exact ⟨_,b_edge a b t n d v⟩
      · refine ⟨_,Or.inr rfl,Or.inl ?_⟩
        rintro ⟨d,w⟩ (e : w = _)
        subst w
        exact ⟨_,b_edge a b t n d v⟩
    | false =>
      have core : ∃ S, (S = src (edges a b t n false) ∨ S = dst (edges a b t n false)) ∧
          ∀ d, (d,true,v) ∈ S := by
        cases v
        · exact ⟨_, Or.inl rfl,fun d => ⟨(d,true,true),rfl⟩⟩
        · exact ⟨_, Or.inr rfl,fun d => ⟨(d,true,false),rfl⟩⟩
      obtain ⟨S,hs,h⟩ := core
      refine ⟨S,hs,?_⟩
      cases u
      · refine Or.inr ⟨true,?_⟩
        rintro ⟨d,w⟩ (e : w = _)
        subst w
        exact ⟨_,h d,b_edge a b t n d v⟩
      · left
        rintro ⟨d,w⟩ (e : w = _)
        subst w
        exact h d

theorem half_pos (a b t : G) (n : ℕ) (v : Bool) (i : Position n) :
    pos a b t (n+1) (Fin.cons v i.1,i.2) =
      pos a b (if v then right t (W a b (n+2)) else t) n i := by
  simp [pos,startAt]

theorem joint (a b t : G) (n : ℕ) :
    right (right t (W a b (n+2))) (W a b (n+1)) =
    right (right t (W a b (n+1))) a := by
  rw [W]; unfold right; group

theorem ends (a b t : G) (n : ℕ) :
    t ∈ Set.range (pos a b t n) ∧ right t (W a b (n+1)) ∈ Set.range (pos a b t n) := by
  induction n generalizing t with
  | zero =>
    refine ⟨⟨(Fin.elim0,false,false),rfl⟩,⟨(Fin.elim0,false,true),?_⟩⟩
    simp only [pos, startAt, right, W]
    group
  | succ n ih =>
    obtain ⟨i,hi⟩ := (ih t).1
    obtain ⟨j,hj⟩ := (ih (right t (W a b (n+2)))).1
    exact ⟨⟨_,(half_pos a b t n false i).trans hi⟩,⟨_,(half_pos a b t n true j).trans hj⟩⟩

/-- Preserving the two forward tables transports all prefixes, including
the vertices traversed backwards in the second half. -/
theorem transport_path (a b t : G) (A B : P) (f : G → P) (n : ℕ)
    (h : ∀ u ∈ Set.range (pos a b t n), ∀ v ∈ Set.range (pos a b t n), ∀ l : Bool,
      right u (if l then b else a) = v → right (f u) (if l then B else A) = f v) :
    ∀ i, f (pos a b t n i) = pos A B (f t) n i := by
  induction n generalizing t with
  | zero =>
    rintro ⟨d,w,v⟩
    have hb := h _ ⟨(d,false,false),rfl⟩ _ ⟨(d,true,false),rfl⟩ true rfl
    have ha := h _ ⟨(d,true,false),rfl⟩ _ ⟨(d,true,true),rfl⟩ false rfl
    have hc := h _ ⟨(d,false,true),rfl⟩ _ ⟨(d,true,true),rfl⟩ true (b_edge a b t 0 d true)
    simp only [pos,startAt,ite_true,Bool.false_eq_true,ite_false] at *
    cases w <;> cases v <;> dsimp only
    · rw [← ha, ← hb] at hc
      rw [← hc]
      unfold right
      group
    · exact hb.symm
    · rw [← ha,← hb]
  | succ n ih =>
    let s := right t (W a b (n+2))
    have sub (v : Bool) : Set.range (pos a b (if v then s else t) n) ⊆
        Set.range (pos a b t (n+1)) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨_,half_pos a b t n v i⟩
    have hrec (v : Bool) := ih (if v then s else t)
      (fun u hu w hw => h u (sub v hu) w (sub v hw))
    have last (u : G) (hu : ∀ i, f (pos a b u n i) = pos A B (f u) n i) :
        f (right u (W a b (n+1))) = right (f u) (W A B (n+1)) := by
      -- The last address is independent of the group and of the letters.
      have fixed (m : ℕ) : ∃ i : Position m, ∀ (K : Type) [Group K] (a b t : K),
          pos a b t m i = right t (W a b (m+1)) := by
        cases m with
        | zero =>
          refine ⟨(Fin.elim0,false,true),?_⟩
          intro K _ a b t
          simp only [pos,startAt,right,W]
          group
        | succ m =>
          refine ⟨(Fin.cons true (fun _ : Fin m => false),false,false),?_⟩
          intro K _ a b t
          have first (k : ℕ) (u : K) : startAt a b u k (fun _ => false) = u := by
            induction k with
            | zero => rfl
            | succ k ih' => rw [startAt]; exact ih'
          rw [half_pos a b t m true ((fun _ => false),false,false)]
          exact first _ _
      obtain ⟨i,hi⟩ := fixed n
      simpa only [hi] using hu i
    have h₁ := last t (hrec false)
    have h₂ := last s (hrec true)
    have hj := h _ (sub false (ends a b t n).2) _ (sub true (ends a b s n).2)
      false (joint a b t n).symm
    change right (f (right t (W a b (n+1)))) A = f (right s (W a b (n+1))) at hj
    rw [h₁,h₂,← joint] at hj
    have hs : right (f t) (W A B (n+2)) = f s :=
      (MulAut.conj (W A B (n+1))⁻¹).injective (by simpa [MulAut.conj_apply,right] using hj)
    rintro ⟨d,w⟩
    rw [← Fin.cons_self_tail d,half_pos a b t n (d 0) (Fin.tail d,w),
      half_pos A B (f t) n (d 0) (Fin.tail d,w),hs]
    cases d 0
    · exact hrec false _
    · exact hrec true _

/-- Lemma 4.2, for every positive depth n+1, with the marked subgroup
itself as domain and a separate injectivity assertion for each class. -/
theorem four_positions (hist : History c p G) (a b t : G) (n : ℕ)
    [Finite (spanMarks (pos a b t n))] :
    ∃ (P : Type) (_ : Group P) (φ : spanMarks (pos a b t n) →* P) (A B T : P),
      V c p P ∧ FaithfulOn (classes n) (mark (pos a b t n)) φ ∧
      ∀ i, φ (mark (pos a b t n) i) = pos A B T n i := by
  classical
  let x := pos a b t n
  have ha : ∀ l, ∃ g : G, ∀ i j, edges a b t n l i j → g * x i * g⁻¹ = x j := by
    intro l
    exact ⟨(if l then b else a)⁻¹,fun i j h => by rw [inv_inv]; exact h⟩
  obtain ⟨P,_,φ,hv,act,hi⟩ := mark_model hist x (four_cover a b t n) ha
  choose u hu using act
  let f : G → P := fun g => if h : g ∈ spanMarks x then φ ⟨g,h⟩ else 1
  have hf (i) : f (x i) = φ (mark x i) := dite_eq_left (mark x i).property
  refine ⟨P,inferInstance,φ,(u false)⁻¹,(u true)⁻¹,f t,hv,hi,fun i => (hf i).symm.trans ?_⟩
  refine transport_path a b t _ _ f n ?_ i
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ l e
  change right (f (x i)) _ = f (x j)
  rw [hf,hf]
  cases l <;> simp only [right,ite_true,Bool.false_eq_true,ite_false,inv_inv]
  · exact hu false i j e
  · exact hu true i j e

end Engel
