module

public import Engel.History
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-! The truncated free associative algebra on two letters. Coefficients
are indexed by binary words, including the empty word. Splitting off
the first letter enumerates all factorizations without duplicates. -/
namespace Engel.NC
variable {p c : ℕ}

abbrev Series (p : ℕ) := List Bool → ZMod p

def conv (f g : Series p) : List Bool → ZMod p
  | [] => f [] * g []
  | a::w => f [] * g (a::w) + conv (fun v => f (a::v)) g w

theorem conv_l (f g h : Series p) (w : List Bool) :
    conv (f+g) h w = conv f h w + conv g h w := by
  induction w generalizing f g with
  | nil => simp [conv,add_mul]
  | cons a w ih =>
    rw [conv,conv.eq_2 f,conv.eq_2 g,show (fun v => (f+g) (a::v)) =
      (fun v => f (a::v)) + (fun v => g (a::v)) from rfl,ih]
    simp only [Pi.add_apply,add_mul]; abel

theorem conv_r (f g h : Series p) (w : List Bool) :
    conv f (g+h) w = conv f g w + conv f h w := by
  induction w generalizing f with
  | nil => simp [conv,mul_add]
  | cons a w ih =>
    rw [conv,conv.eq_2 f g,conv.eq_2 f h,ih]
    simp only [Pi.add_apply,mul_add]; abel

theorem conv_scale (f g : Series p) (r : ZMod p) (w : List Bool) :
    conv (fun u => r * f u) g w = r * conv f g w := by
  induction w generalizing f with
  | nil => simp [conv,mul_assoc]
  | cons a w ih =>
    rw [conv,conv.eq_2 f,ih (fun v => f (a::v)),mul_add,mul_assoc]

theorem conv_assoc (f g h : Series p) (w : List Bool) :
    conv (conv f g) h w = conv f (conv g h) w := by
  induction w generalizing f with
  | nil => simp [conv,mul_assoc]
  | cons a w ih =>
    have e : (fun v => conv f g (a::v)) =
        (fun v => f [] * g (a::v)) + conv (fun v => f (a::v)) g := by
      funext v; rw [Pi.add_apply,conv]
    rw [conv,conv.eq_2 f (conv g h),conv.eq_2 g h,e,conv_l,conv_scale (fun v => g (a::v)),ih,conv]
    ring

theorem conv_zero (f : Series p) (w : List Bool) :
    conv 0 f w = 0 ∧ conv f 0 w = 0 := by
  have a := conv_l 0 0 f w
  have b := conv_r f 0 0 w
  simp only [add_zero] at a b
  exact ⟨(add_left_cancel (a.symm.trans (add_zero _).symm)),(add_left_cancel (b.symm.trans (add_zero _).symm))⟩

def mono (w : List Bool) : Series p := fun v => if v = w then 1 else 0

theorem conv_one (f : Series p) (w : List Bool) :
    conv (mono []) f w = f w ∧ conv f (mono []) w = f w := by
  induction w generalizing f with
  | nil => simp [conv,mono]
  | cons a w ih =>
    have e : (fun v => (mono [] : Series p) (a::v)) = 0 := by funext v; simp [mono]
    constructor
    · rw [conv,e,(conv_zero f w).1]; simp [mono]
    · rw [conv,(ih _).2]; simp [mono]

theorem conv_congr {f g f' g' : Series p} (w : List Bool)
    (h : ∀ v : List Bool, v.length ≤ w.length → f v = f' v)
    (k : ∀ v : List Bool, v.length ≤ w.length → g v = g' v) :
    conv f g w = conv f' g' w := by
  induction w generalizing f f' with
  | nil => rw [conv,conv,h _ le_rfl,k _ le_rfl]
  | cons a w ih =>
    rw [conv,conv,h _ (Nat.zero_le _),k _ le_rfl]
    exact congrArg (_ + ·) (ih (fun v hv => h (a::v) (by simpa using hv))
      (fun v hv => k v (by simp; omega)))

theorem conv_vanish (f g : Series p) (i j : ℕ)
    (hf : ∀ v : List Bool, v.length < i → f v = 0)
    (hg : ∀ v : List Bool, v.length < j → g v = 0)
    (w : List Bool) (hw : w.length < i+j) : conv f g w = 0 := by
  induction w generalizing f i with
  | nil =>
    rw [conv]
    by_cases h : 0 < i
    · rw [hf [] h,zero_mul]
    rw [hg [] (by simp at *; omega),mul_zero]
  | cons a w ih =>
    rw [conv,ih (fun u => f (a::u)) (i-1) (fun v hv => hf _ (by simp; omega))
      (by simp at hw; omega),add_zero]
    by_cases h : 0 < i
    · rw [hf [] h,zero_mul]
    rw [hg _ (by omega),mul_zero]

def Poly (c p : ℕ) := {w : List Bool // w.length ≤ c} → ZMod p

instance plus : AddCommGroup (Poly c p) :=
  inferInstanceAs (AddCommGroup ({w : List Bool // w.length ≤ c} → ZMod p))

def coeff (f : Poly c p) : Series p := fun w => if h : w.length ≤ c then f ⟨w,h⟩ else 0

def cut (c : ℕ) (f : Series p) : Poly c p := fun w => f w.val

theorem read_cut (f : Series p) (w : List Bool) (h : w.length ≤ c) : coeff (cut c f) w = f w := by
  simp [coeff,h,cut]

theorem ext {f g : Poly c p} (h : ∀ w : List Bool, w.length ≤ c → coeff f w = coeff g w) :
    f = g := by
  funext w
  simpa [coeff,w.property] using h w.val w.property

theorem coeff_add (f g : Poly c p) : coeff (f+g) = coeff f + coeff g := by
  funext w
  simp only [coeff,Pi.add_apply]
  split
  · rfl
  · simp

theorem coeff_zero : coeff (0 : Poly c p) = 0 := by
  funext w
  simp only [coeff]; split <;> rfl

instance times : Mul (Poly c p) := ⟨fun f g => cut c (conv (coeff f) (coeff g))⟩
instance unit : One (Poly c p) := ⟨cut c (mono [])⟩

theorem coeff_one : coeff (1 : Poly c p) = mono [] := by
  funext w
  by_cases h : w.length ≤ c
  · exact read_cut _ _ h
  have hn : w ≠ [] := by rintro rfl; simp at h
  simp [coeff,h,mono,hn]

theorem coeff_mul (f g : Poly c p) (w : List Bool) (h : w.length ≤ c) :
    coeff (f*g) w = conv (coeff f) (coeff g) w := read_cut _ _ h

instance algebraRing : Ring (Poly c p) where
  mul_assoc f g h := by
    apply ext
    intro w hw
    rw [coeff_mul _ _ _ hw,coeff_mul f _ _ hw]
    exact (conv_congr w (fun _ hv => coeff_mul f g _ (hv.trans hw)) (fun _ _ => rfl)).trans
      ((conv_assoc _ _ _ _).trans (conv_congr w (fun _ _ => rfl)
        (fun _ hv => (coeff_mul g h _ (hv.trans hw)).symm)))
  mul_one f := ext fun w h => by rw [coeff_mul _ _ _ h,coeff_one,(conv_one _ _).2]
  one_mul f := ext fun w h => by rw [coeff_mul _ _ _ h,coeff_one,(conv_one _ _).1]
  mul_zero f := ext fun w h => by rw [coeff_mul _ _ _ h,coeff_zero,(conv_zero _ _).2]; rfl
  zero_mul f := ext fun w h => by rw [coeff_mul _ _ _ h,coeff_zero,(conv_zero _ _).1]; rfl
  left_distrib f g h := ext fun w h' => by
    rw [coeff_mul _ _ _ h',coeff_add,conv_r,coeff_add,Pi.add_apply,coeff_mul _ _ _ h',coeff_mul _ _ _ h']
  right_distrib f g h := ext fun w h' => by
    rw [coeff_mul _ _ _ h',coeff_add,conv_l,coeff_add,Pi.add_apply,coeff_mul _ _ _ h',coeff_mul _ _ _ h']
theorem coeff_sub (f g : Poly c p) : coeff (f-g) = coeff f - coeff g := by
  funext w
  simp only [coeff,Pi.sub_apply]
  split
  · rfl
  · simp

def Deep (i : ℕ) (f : Poly c p) : Prop := ∀ w : List Bool, w.length < i → coeff f w = 0

theorem Deep.prod {i j : ℕ} {f g : Poly c p} (a : Deep i f) (b : Deep j g) :
    Deep (i+j) (f*g) := by
  intro w h
  by_cases hc : w.length ≤ c
  · rw [coeff_mul _ _ w hc]
    exact conv_vanish _ _ _ _ a b w h
  simp [coeff,hc]

theorem Deep.left {i : ℕ} {f : Poly c p} (a : Deep i f) (g : Poly c p) : Deep i (f*g) :=
  a.prod (j := 0) (fun _ h => (Nat.not_lt_zero _ h).elim)

theorem Deep.sub {i : ℕ} {f g : Poly c p} (a : Deep i f) (b : Deep i g) : Deep i (f-g) := by
  intro w h
  rw [coeff_sub,Pi.sub_apply,a w h,b w h,sub_zero]

theorem Deep.add {i : ℕ} {f g : Poly c p} (a : Deep i f) (b : Deep i g) : Deep i (f+g) := by
  intro w h
  rw [coeff_add,Pi.add_apply,a w h,b w h,add_zero]

theorem Deep.pow {f : Poly c p} (a : Deep 1 f) (n : ℕ) : Deep n (f^n) := by
  induction n with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih => rw [pow_succ]; exact ih.prod a

theorem Deep.zero {f : Poly c p} {i : ℕ} (a : Deep i f) (hi : c < i) : f = 0 :=
  ext fun w hw => by rw [a w (hw.trans_lt hi), coeff_zero]; rfl

theorem cast_p : (p : Poly c p) = 0 := by
  rw [← nsmul_one]
  funext w
  change p • ((1 : Poly c p) w) = (0 : ZMod p)
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

theorem unipotent {f : Poly c p} (hp : p.Prime) (hc : c < p) (a : Deep 1 f) :
    (1+f)^p = 1 := by
  rw [Commute.add_pow_prime_eq hp (Commute.one_left f),cast_p,(a.pow p).zero hc]
  simp

instance polyFinite [NeZero p] : Finite (Poly c p) := by
  have : Finite {w : List Bool // w.length ≤ c} := (List.finite_length_le Bool c).to_subtype
  unfold Poly
  infer_instance

end Engel.NC
