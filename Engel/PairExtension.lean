module

public import Engel.CyclicLamps

@[expose] public section

namespace Engel.Lamps
open NC Subgroup
variable {C H : Type} [Group C] [Group H] {s : Size}

theorem at_index {I : Type} (f h : I → C) (n : ℕ) (j : I) :
    e f h n j = e (f j) (h j) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [e,Pi.mul_apply,Pi.inv_apply,ih]

theorem pulse (big : 21 < s.p) (x y z : C) (m : ℕ) (hm : 0 < m) :
    circuit s x y z (e (tap s 0) (tap s 10) m) = single (0 : ZMod s.p) (e x z m) := by
  rw [map_e,tap_eval,tap_eval,← map_e,single_apply]
  apply congrArg lamp
  funext i
  rw [at_index,add_zero]
  by_cases he : i = 0
  · rw [ite_eq_left he,he,zero_add,(connect big x y z).1,(connect big x y z).2.2]
  rw [ite_eq_right he]
  apply e_persist (i := 1) _ hm
  rcases separate big x y z i he with h|h <;> simp [h,e]

theorem extract_single {I : Type} [DecidableEq I] (i : I) (f : I → C) (s : C) :
    extract (lamp f) (single i s) = single i (extract (f i) s) := by
  rw [single_apply,single_apply,extract,← map_inv,← map_mul,← map_mul,
    ← map_inv,← map_inv,← map_mul,← map_mul,← map_mul]
  apply congrArg lamp
  funext j
  by_cases h : j = i <;> simp [Pi.mul_apply,Pi.inv_apply,h,extract]

def letter (s : Size) (m n : ℕ) : PairFree s :=
  extract (tap s 3) ((e (tap s 0) (tap s 10) m)^(2*n+1))

def alphabet (s : Size) (m : ℕ) := FreeGroup.lift (letter s m)

noncomputable def readout (s : Size) (m : ℕ) (a : ℕ → C) : PairFree s →* Wr (Deck C) (ZMod s.p) :=
  circuit s (slide (Wr C ℤ) (1 : ℤ)) (lamp (bank ((-2:ℤ)^m) a)) (mirror (Wr C ℤ))

theorem read_letter (big : 21 < s.p) (a : ℕ → C) (m : ℕ) (hm : 0 < m)
    (pos : 0 < (-2:ℤ)^m) (n : ℕ) :
    readout s m a (letter s m n) = single (0 : ZMod s.p) (copy (a n)) := by
  have map_extract {G H : Type} [Group G] [Group H] (q : G →* H) (x z : G) :
      q (extract x z) = extract (q x) (q z) := by simp only [extract,map_mul,map_inv]
  rw [readout,letter,map_extract,map_pow,pulse big _ _ _ _ hm,repeated,
    ← map_pow,reach,tap_eval,extract_single,zero_add,(connect big _ _ _).2.1,copy_at pos]

theorem interpret (big : 21 < s.p) (q : FreeGroup ℕ →* C) (m : ℕ) (hm : 0 < m)
    (pos : 0 < (-2:ℤ)^m) :
    (readout s m (q ∘ FreeGroup.of)).comp (alphabet s m) =
      ((single (0 : ZMod s.p)).comp copy).comp q := by
  apply FreeGroup.ext_hom
  intro n
  rw [MonoidHom.comp_apply,alphabet,FreeGroup.lift_apply_of]
  exact read_letter big _ _ hm pos n

theorem faithful (big : 21 < s.p) {m : ℕ} (hm : 0 < m) (pos : 0 < (-2:ℤ)^m) :
    Function.Injective (alphabet s m) := by
  have eq := interpret big (MonoidHom.id (FreeGroup ℕ)) m hm pos
  exact Function.Injective.of_comp (f := readout s m (MonoidHom.id _ ∘ FreeGroup.of))
    (show Function.Injective ((readout s m (MonoidHom.id _ ∘ FreeGroup.of)).comp
      (alphabet s m)) from eq.symm ▸ (single_inj _).comp copy_inj)

theorem extend (big : 21 < s.p) {m : ℕ} (hm : 0 < m) (pos : 0 < (-2:ℤ)^m)
    (U : Subgroup (FreeGroup ℕ)) [U.Normal] :
    ∃ P : Subgroup (PairFree s), P.Normal ∧ P.comap (alphabet s m) = U := by
  let q := QuotientGroup.mk' U
  let h := readout s m (q ∘ FreeGroup.of)
  refine ⟨h.ker,inferInstance,?_⟩
  ext w
  change h (alphabet s m w) = 1 ↔ w ∈ U
  rw [← MonoidHom.comp_apply,show h.comp (alphabet s m) = _ from interpret big q m hm pos,
    MonoidHom.comp_apply,MonoidHom.comp_apply]
  rw [map_eq_one_iff _ (single_inj _),map_eq_one_iff _ copy_inj]
  exact QuotientGroup.eq_one_iff _

theorem invisible {m : ℕ} (q : PairFree s →* H) (h : Law m H) :
    (alphabet s m).range ≤ q.ker := by
  have eq : q.comp (alphabet s m) = 1 := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,alphabet,FreeGroup.lift_apply_of,letter,extract,
      map_mul,map_pow,map_inv,map_e,h _ _]
    simp
  rintro _ ⟨x,rfl⟩
  exact DFunLike.congr_fun eq x

end Engel.Lamps
