module

public import Engel.RotationCrossing

@[expose] public section

namespace Engel.Stage.Rotors
open Subgroup
variable {Y : Stage} {D ρ : ℝ} (R : Y.Rotors D ρ) (x y : Y.X)

def closeGroup : Subgroup Y.G :=
  closure {g | ∃ a, R.Near x y a ∧ g ∈ R.N a}

/-- Reduced strings based at the apices close to the chosen side.
Each letter is recorded before applying the preceding rotations. -/
inductive Run : ℕ → Y.X → Y.G → Prop
  | last {a : Y.X} {r : Y.G} (ha : R.Near x y a) (hr : r ∈ R.N a)
    (ne : r ≠ 1) : Run 0 a r
  | more {n : ℕ} {a b : Y.X} {r g : Y.G} (ha : R.Near x y a) (hr : r ∈ R.N a)
    (ne : r ≠ 1) (diff : a ≠ b) (tail : Run n b g) : Run (n+1) a (r*g)

def Reduced (g : Y.G) : Prop := g = 1 ∨ ∃ n a, R.Run x y n a g

variable {R x y} {J : Subgroup Y.G} {n : ℕ} {a b u v o : Y.X} {g r : Y.G}

theorem Near.sub (h : R.Near x y a) : R.N a ≤ R.closeGroup x y :=
  fun _ m => subset_closure ⟨a,h,m⟩

theorem Balanced.contains (h : R.Balanced J x o y) : R.closeGroup x y ≤ J := by
  apply (closure_le _).mpr
  rintro g ⟨a,ha,m⟩
  exact h.sub _ ha.1 m

theorem Run.head (s : R.Run x y n a g) : R.Near x y a := by
  cases s with
  | last h _ _ => exact h
  | more h _ _ _ _ => exact h

theorem Reduced.prepend (s : R.Reduced x y g) (ha : R.Near x y a) (m : r ∈ R.N a) :
    R.Reduced x y (r*g) := by
  by_cases ne : r = 1
  · rwa [ne,one_mul]
  rcases s with rfl|⟨n,b,t⟩
  · rw [mul_one]; exact Or.inr ⟨_,_,.last ha m ne⟩
  by_cases diff : a = b
  case neg => exact Or.inr ⟨_,_,.more ha m ne diff t⟩
  subst b
  cases t with
  | @last _ w _ mw _ =>
    by_cases f : r*g = 1
    · exact Or.inl f
    exact Or.inr ⟨_,_,.last ha ((R.N a).mul_mem m mw) f⟩
  | @more k _ c w z _ mw _ d tail =>
    rw [← mul_assoc]
    by_cases f : r*w = 1
    · rw [f,one_mul]; exact Or.inr ⟨_,_,tail⟩
    exact Or.inr ⟨_,_,.more ha ((R.N a).mul_mem m mw) f d tail⟩

theorem reduce_close (hg : g ∈ R.closeGroup x y) : R.Reduced x y g := by
  unfold closeGroup at hg
  induction hg using Subgroup.closure_induction_left with
  | one => exact Or.inl rfl
  | mul_left t ht k _ ih =>
    obtain ⟨w,h,m⟩ := ht
    exact ih.prepend h m
  | inv_mul_cancel t ht k _ ih =>
    obtain ⟨w,h,m⟩ := ht
    exact ih.prepend h ((R.N w).inv_mem m)

/-- The two lists describe the same edges. Only the second list
is developed by the cumulative products of the word. -/
structure Diagram (R : Y.Rotors D ρ) (x y : Y.X) (n : ℕ)
    (w z : ℕ → Y.X) : Prop where
  path : Broken z (n+2) (12*D) D
  marks : ∀ i ≤ n+2, R.Mark x y (w i)
  edges : ∀ i < n+2, 0 < i → i+1 < n+2 → 2*ρ ≤ dist (w i) (w (i+1))
  link : ∀ i < n+2, ∃ k ∈ R.closeGroup x y, z i = k • w i ∧ z (i+1) = k • w (i+1)

theorem Run.diagram (s : R.Run x y n a g) (h : R.Balanced J x o y)
    (hu : R.Mark x y u) (hv : R.Mark x y v) :
    ∃ w z, R.Diagram x y n w z ∧ w 0 = u ∧ w 1 = a ∧ w (n+2) = v ∧
      z 0 = u ∧ z 1 = a ∧ z (n+2) = g • v := by
  induction s generalizing u with
  | @last a r ha hr ne =>
    let w := fun i : ℕ => if i = 0 then u else if i = 1 then a else v
    let z := fun i : ℕ => if i = 0 then u else if i = 1 then a else r • v
    refine ⟨w,z,⟨⟨R.delta.le,by linarith [R.delta],R.hyp,?_,?_⟩,?_,?_,?_⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      exact h.bend ha.1 hr ne hu hv
    · intros; omega
    · intro i hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · exact hu
      · exact Or.inr ha
      exact hv
    · intros; omega
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨1,one_mem _,(one_smul _ _).symm,(one_smul _ _).symm⟩
    exact ⟨r,ha.sub hr,(R.fix a ha.1 r hr).symm,rfl⟩
  | @more n a b r g ha hr ne diff tail ih =>
    obtain ⟨w,z,p,wa,wb,wv,za,zb,zv⟩ := ih (Or.inr ha)
    let f : ℕ → Y.X := fun i => Nat.casesOn i u w
    let t : ℕ → Y.X := fun i => Nat.casesOn i u (fun j => r • z j)
    have fs (i : ℕ) : f (i+1) = w i := rfl
    have ts (i : ℕ) : t (i+1) = r • z i := rfl
    have first : t 1 = a := by change r • z 0 = a; rw [za,R.fix a ha.1 r hr]
    refine ⟨f,t,⟨⟨R.delta.le,by linarith [R.delta],R.hyp,?_,?_⟩,?_,?_,?_⟩,
      rfl,wa,wv,rfl,first,by rw [ts,zv,mul_smul]⟩
    · rintro (_|i) hi
      · change gp u (r • z 1) (t 1) ≤ _
        rw [first,zb]
        exact h.bend ha.1 hr ne hu (Or.inr tail.head)
      rw [ts i,ts (i+2),ts (i+1),gp_iso]
      exact p.path.turn i (by omega)
    · rintro (_|i) hi hi'
      · omega
      rw [ts i,ts (i+1),Y.iso]
      by_cases eq : i = 0
      · rw [eq,za,zb]
        linarith [R.sep _ ha.1 _ tail.head.1 diff,R.scale,R.delta]
      exact p.path.long i (by omega) (by omega)
    · rintro (_|i) hi
      · exact hu
      exact p.marks i (by omega)
    · rintro (_|i) hi pos hi'
      · omega
      rw [fs i,fs (i+1)]
      by_cases eq : i = 0
      · rw [eq,wa,wb]; exact R.sep _ ha.1 _ tail.head.1 diff
      exact p.edges i (by omega) (by omega) (by omega)
    rintro (_|i) hi
    · refine ⟨1,one_mem _,(one_smul _ _).symm,?_⟩
      rw [one_smul]; exact first.trans wa.symm
    obtain ⟨k,hk,e,f'⟩ := p.link i (by omega)
    refine ⟨r*k,mul_mem (ha.sub hr) hk,?_,?_⟩
    · rw [ts i,fs i,e,mul_smul]
    rw [ts (i+1),fs (i+1),f',mul_smul]

theorem Balanced.inside (h : R.Balanced J x o y) (m : g ∈ R.closeGroup x y) :
    dist x y ≤ dist x (g • y) + 100*D := by
  rcases reduce_close m with rfl|⟨n,a,s⟩
  · rw [one_smul]; linarith [R.delta]
  obtain ⟨w,z,p,start,_,stop,l,_,r⟩ := s.diagram h (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl))
  apply h.crossing (h.contains m) start stop l r p.path p.marks p.edges
  intro i hi
  obtain ⟨k,mem,e,f⟩ := p.link i hi
  exact ⟨k,h.contains mem,e,f⟩

end Engel.Stage.Rotors
