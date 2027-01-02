module

public import Engel.LeadingWords
public import Engel.Sandwich

@[expose] public section

namespace Engel.Standard
open Thin
variable {p : ℕ} [Fact p.Prime] {L : Type} [LieRing L] [LieAlgebra (ZMod p) L]

theorem closed_sandwich (big : 2 < p) {x y : L} (a : Sandwich x) (b : Sandwich y) :
    Sandwich ⁅x,y⁆ := by
  apply sandwich_of_square big
  intro v
  rw [lie_lie,lie_lie x y v,lie_sub,lie_sub,lie_sub,lie_sub,a.1,b.1,b.2,a.2]
  simp

variable {α : Type} [LinearOrder α] (p : ℕ) [Fact p.Prime] [LieAlgebra (ZMod p) L]
  (f : α → L)

theorem good_value (big : 2 < p) (h : ∀ i, Sandwich (f i))
    (w : List α) (t : Good w) : ∃ x : L, Sandwich x ∧ Leads (left p ∘ f) w (left p x) := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases l : 1 < w.length
    · obtain ⟨a,b,e,r,rfl,j⟩ := factor t l
      have s := List.length_pos_iff.mpr e.1
      have u := List.length_pos_iff.mpr r.1
      obtain ⟨x,hx,m⟩ := ih a (show a.length < (a++b).length by rw [List.length_append]; omega) e
      obtain ⟨y,hy,n⟩ := ih b (show b.length < (a++b).length by rw [List.length_append]; omega) r
      have eq : left p ⁅x,y⁆ = left p x * left p y - left p y * left p x :=
        LinearMap.ext fun v => lie_lie x y v
      exact ⟨_,closed_sandwich big hx hy,by rw [eq]; exact m.bracket n j⟩
    cases w with
    | nil => exact (t.1 rfl).elim
    | cons i w =>
      have e : w = [] := by rw [List.length_cons] at l; exact List.length_eq_zero_iff.mp (by omega)
      rw [e]
      exact ⟨_,h i,Leads.single _ i⟩

theorem forbidden (big : 2 < p) (h : ∀ i, Sandwich (f i))
    {w} (t : Pattern w) : w ∉ essential (left p ∘ f) := by
  suffices Leads (left p ∘ f) w 0 from fun m => m (by simpa [Leads] using this)
  cases t with
  | square i =>
    have e : left p (f i) * left p (f i) = 0 := LinearMap.ext (h i).1
    rw [← e]
    exact (Leads.single _ i).mul (Leads.single _ i)
  | outside i u =>
    obtain ⟨x,_,m⟩ := good_value p f big h _ u
    have e : left p (f i) * (left p x * left p (f i)) = 0 :=
      LinearMap.ext ((h i).2 x)
    rw [← e]
    exact (Leads.single _ i).mul (m.mul (Leads.single _ i))
  | inside i u =>
    obtain ⟨x,s,m⟩ := good_value p f big h _ u
    have e : left p x * left p (f i) * left p x = 0 := LinearMap.ext (s.2 (f i))
    rw [← e]
    exact (m.mul (Leads.single _ i)).mul m

/-- Uniform nilpotence for products of adjoints of finitely many sandwiches. -/
theorem sandwich_bound [Finite α] (big : 2 < p) :
    ∃ n, ∀ (f : α → L), (∀ i, Sandwich (f i)) →
      ∀ w : List α, w.length = n → value (left p ∘ f) w = 0 := by
  let S := {w : List α | ∃ f : α → L, (∀ i, Sandwich (f i)) ∧ w ∈ essential (left p ∘ f)}
  by_contra! no
  have h : Long S := by
    constructor
    · rintro u v e ⟨g,m,t⟩
      exact ⟨g,m,essential_closed _ e t⟩
    intro n
    obtain ⟨g,m,w,l,t⟩ := no n
    obtain ⟨v,k,r⟩ := essential_word l t
    exact ⟨v,⟨g,m,k⟩,r⟩
  obtain ⟨_,⟨g,m,t⟩,q⟩ := pattern h
  exact forbidden p g big m q t

end Engel.Standard
