module

public import Engel.ThinCube

@[expose] public section

namespace Engel.Quadratic
variable {K : Type} [Field K] {J : Type} [AddCommGroup J] [Module K J]

/-- Vector-valued polynomial functions described by their divided differences. -/
def Degree : ℕ → (K → J) → Prop
  | 0,f => ∀ s t, f t = f s
  | n+1,f => ∀ s, ∃ g, Degree n g ∧ ∀ t, f t = f s + (t-s) • g t

namespace Degree
variable {n : ℕ} {f g : K → J}

theorem const (n) (v : J) : Degree n (fun _ : K => v) := by
  induction n generalizing v with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih 0,by simp⟩

theorem add (hf : Degree n f) (hg : Degree n g) : Degree n (fun t => f t + g t) := by
  induction n generalizing f g with
  | zero => exact fun s t => congrArg₂ (·+·) (hf s t) (hg s t)
  | succ n ih =>
    intro s
    obtain ⟨F,h,u⟩ := hf s
    obtain ⟨G,k,v⟩ := hg s
    refine ⟨_,ih h k,fun t => ?_⟩
    dsimp only
    rw [u t,v t,smul_add]
    abel

theorem map (hf : Degree n f) (A : Module.End K J) : Degree n (fun t => A (f t)) := by
  induction n generalizing f with
  | zero => exact fun s t => congrArg A (hf s t)
  | succ n ih =>
    intro s
    obtain ⟨F,h,u⟩ := hf s
    refine ⟨_,ih h,fun t => ?_⟩
    dsimp only
    rw [u t,map_add,map_smul]

theorem raise (hf : Degree n f) : Degree (n+1) f := by
  induction n generalizing f with
  | zero => exact fun s => ⟨_,const 0 0,fun t => by simpa using hf s t⟩
  | succ n ih =>
    intro s
    obtain ⟨F,h,u⟩ := hf s
    exact ⟨_,ih h,u⟩

theorem times (hf : Degree n f) : Degree (n+1) (fun t => t • f t) := by
  intro s
  cases n with
  | zero =>
    refine ⟨f,hf,fun t => ?_⟩
    dsimp only
    rw [← hf s t,sub_smul]
    abel
  | succ n =>
    obtain ⟨F,h,u⟩ := hf s
    refine ⟨_,hf.add (h.raise.map (s • (1 : Module.End K J))),fun t => ?_⟩
    change t • f t = s • f s + (t-s) • (f t + s • F t)
    rw [smul_add,smul_comm (t-s) s,← add_assoc,add_right_comm,← smul_add,← u,sub_smul]
    abel

theorem monomial (n) (v : J) : Degree n (fun t : K => t^n • v) := by
  induction n with
  | zero => simpa using (const (K := K) 0 v)
  | succ n ih => simpa only [pow_succ',smul_smul] using ih.times

theorem vanish (hf : Degree n f) (S : Finset K) (many : n < S.card)
    (h : ∀ t ∈ S, f t = 0) (x) : f x = 0 := by
  classical
  induction n generalizing f S x with
  | zero =>
    obtain ⟨s,hs⟩ := Finset.card_pos.mp many
    exact (hf s x).trans (h s hs)
  | succ n ih =>
    obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨g,d,e⟩ := hf s
    have hg : g x = 0 := by
      apply ih d (S.erase s) (by rw [Finset.card_erase_of_mem hs]; omega)
      intro t ht
      obtain ⟨ne,m⟩ := Finset.mem_erase.mp ht
      have z := e t
      rw [h _ m,h _ hs,zero_add] at z
      have u := congrArg (fun a : J => (t-s)⁻¹ • a) z.symm
      simpa only [smul_smul,inv_mul_cancel₀ (sub_ne_zero.mpr ne),one_smul,smul_zero] using u
    rw [e,h _ hs,hg,smul_zero,add_zero]

end Degree
end Engel.Quadratic
