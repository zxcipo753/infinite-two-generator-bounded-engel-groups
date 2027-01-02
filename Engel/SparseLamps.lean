module

public import Engel.ShiftLamps

@[expose] public section

namespace Engel.Lamps
variable {C : Type} [Group C]

abbrev Deck (C : Type) [Group C] := Wr (Wr C ℤ) ℤ

def label (d : ℤ) (n : ℕ) : ℤ := d * (2*n+1 : ℤ)

theorem label_pos {d : ℤ} (h : 0 < d) (n : ℕ) : 0 < label d n := by
  unfold label
  positivity

theorem label_inj {d : ℤ} (h : 0 < d) : Function.Injective (label d) := by
  intro i j eq
  have := mul_left_cancel₀ h.ne' eq
  omega

theorem disjoint {d : ℤ} (h : 0 < d) (i n j : ℕ) : label d i + label d n ≠ label d j := by
  unfold label
  rw [← mul_add]
  intro eq
  have := mul_left_cancel₀ h.ne' eq
  omega

noncomputable def bank (d : ℤ) (a : ℕ → C) (i : ℤ) : Wr C ℤ := by
  classical
  exact if i = 0 then slide C (1 : ℤ) else
    if h : ∃ n, label d n = i then cut (a h.choose) else 1

theorem bank_at {d : ℤ} (h : 0 < d) (a : ℕ → C) (n : ℕ) :
    bank d a (label d n) = cut (a n) := by
  have e : ∃ i, label d i = label d n := ⟨n,rfl⟩
  rw [bank,ite_eq_right (label_pos h n).ne',dite_eq_left e,label_inj h e.choose_spec]

theorem sparse {d : ℤ} (h : 0 < d) (a : ℕ → C) (n : ℕ) (i : ℤ) (ne : i ≠ 0) :
    bank d a i = 1 ∨ bank d a (i + label d n) = 1 := by
  by_cases e : ∃ j, label d j = i
  · obtain ⟨j,rfl⟩ := e
    right
    rw [bank,ite_eq_right (add_pos (label_pos h j) (label_pos h n)).ne',dite_eq_right]
    exact fun ⟨k,hk⟩ => disjoint h j n k hk.symm
  exact Or.inl (by rw [bank,ite_eq_right ne,dite_eq_right e])

def copy : C →* Deck C := (single (0 : ℤ)).comp (single (0 : ℤ))

theorem copy_inj : Function.Injective (copy (C := C)) :=
  (single_inj _).comp (single_inj _)

def extract {G : Type} [Group G] (f s : G) : G :=
  f * (s*f*s⁻¹) * f⁻¹ * (s*f*s⁻¹)⁻¹

theorem copy_at {d : ℤ} (h : 0 < d) (a : ℕ → C) (n : ℕ) :
    extract (lamp (bank d a)) (slide (Wr C ℤ) (label d n)) = copy (a n) := by
  rw [extract,shifted,← map_inv,← map_inv,← map_mul,← map_mul,← map_mul,
    copy,MonoidHom.comp_apply,single_apply]
  apply congrArg lamp
  funext i
  simp only [Pi.mul_apply,Pi.inv_apply]
  by_cases hi : i = 0
  · rw [ite_eq_left hi,hi,zero_add,bank_at h,show bank d a 0 = slide C (1:ℤ) by rw [bank,ite_eq_left rfl]]
    exact jump _
  rw [ite_eq_right hi]
  rcases sparse h a n i hi with e|e <;> simp [e]

theorem slide_pow {I : Type} [AddCommGroup I] (d : I) (n : ℕ) :
    (slide C d)^n = slide C (n • d) := by
  induction n with
  | zero => rw [zero_smul,slide_zero,pow_zero]
  | succ n ih => rw [pow_succ,ih,succ_nsmul,slide_add]

theorem reach (d : ℤ) (n : ℕ) : (slide C d)^(2*n+1) = slide C (label d n) := by
  rw [slide_pow,label,nsmul_eq_mul,mul_comm d]
  push_cast
  rfl

end Engel.Lamps
