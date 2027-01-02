module

public import Engel.SymbolSystem

@[expose] public section

namespace Engel.Graded.System
variable {G A B : Type} [Group G] [Ring A] [Ring B] {S : System G A B}

/-- The lowest homogeneous part, measured in the variable ρ(g)-1
after reduction modulo the parameter. A multiple of the parameter
has zero component at every degree. -/
inductive Form (S : System G A B) : ℤ → (G → A) → (B → B) → Prop
  | scalar {a b} (c : Commute S.t a) (r : S.red a b) :
      Form S 0 (fun _ => a) (fun _ => b)
  | var : Form S 1 S.diff id
  | zero (n) : Form S n (fun _ => 0) (fun _ => 0)
  | add {n F H f h} : Form S n F f → Form S n H h →
      Form S n (fun g => F g + H g) (fun x => f x + h x)
  | mul {i j F H f h} : Form S i F f → Form S j H h →
      Form S (i+j) (fun g => F g * H g) (fun x => f x * h x)
  | lower {i F f} : Form S i F f → Form S (i-1) F (fun _ => 0)
  | parameter {i F f d} (n) (hd : 0 < d) : Form S i F f →
      Form S n (fun g => S.t^d * F g) (fun _ => 0)

namespace Form
variable {n : ℤ} {F : G → A} {f : B → B}

theorem central (q : S.Form n F f) (g : G) : Commute S.t (F g) := by
  induction q with
  | scalar c _ => exact c
  | var => exact S.central_diff _
  | zero => exact Commute.zero_right _
  | add _ _ a b => exact a.add_right b
  | mul _ _ a b => exact a.mul_right b
  | lower _ a => exact a
  | parameter _ _ _ a => exact ((Commute.refl _).pow_right _).mul_right a

theorem constant_term (q : S.Form n F f) (x : B) :
    ∃ b, S.red (F 1) b ∧ (0 < n → b = 0) ∧ (n < 0 → f x = 0) ∧ (n = 0 → f x = b) := by
  induction q with
  | scalar _ r => exact ⟨_,r,by simp,by simp,fun _ => rfl⟩
  | var => exact ⟨0,S.red_diff _,fun _ => rfl,by simp,by simp⟩
  | zero => exact ⟨0,S.zero,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  | add _ _ a b =>
    obtain ⟨a,ha,pa,na,ea⟩ := a
    obtain ⟨b,hb,pb,nb,eb⟩ := b
    exact ⟨_,S.add ha hb,fun h => by rw [pa h,pb h,add_zero],
      fun h => by dsimp only; rw [na h,nb h,add_zero],fun h => by dsimp only; rw [ea h,eb h]⟩
  | @mul i j _ _ _ _ _ _ a b =>
    obtain ⟨a,ha,pa,na,ea⟩ := a
    obtain ⟨b,hb,pb,nb,eb⟩ := b
    refine ⟨_,S.mul ha hb,?_,?_,?_⟩
    · intro h
      rcases lt_or_ge 0 i with hi|hi
      · rw [pa hi,zero_mul]
      rw [pb (by omega),mul_zero]
    · intro h
      dsimp only
      rcases lt_or_ge i 0 with hi|hi
      · rw [na hi,zero_mul]
      rw [nb (by omega),mul_zero]
    intro h
    dsimp only
    rcases lt_trichotomy i 0 with hi|hi|hi
    · rw [na hi,pb (by omega),zero_mul,mul_zero]
    · rw [ea hi,eb (by omega)]
    rw [pa hi,nb (by omega),zero_mul,mul_zero]
  | lower _ a =>
    obtain ⟨a,r,p,_⟩ := a
    exact ⟨a,r,fun _ => p (by omega),fun _ => rfl,fun _ => (p (by omega)).symm⟩
  | @parameter _ _ _ d _ hd _ a =>
    obtain ⟨a,r,_⟩ := a
    have h := S.mul (S.red_pow S.param d) r
    rw [zero_pow hd.ne',zero_mul] at h
    exact ⟨0,h,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

end Form

/-- D x y is the directional derivative of f at x in direction y.
The last field supplies an exact divided difference upstairs. -/
structure Derives (S : System G A B) (n : ℤ) (F : G → A) (f : B → B)
    (D : B → B → B) : Prop where
  add : ∀ x y z, D x (y+z) = D x y + D x z
  euler : ∀ x, D x x = n • f x
  step : ∀ {h d a y}, S.Initial h d a y →
    ∃ H, S.Form (n-1) H (fun x => D x y) ∧ ∀ g, F (g*h) = F g + S.t^d * H g

namespace Derives
variable {i j : ℤ} {F H : G → A} {f h : B → B} {D E : B → B → B}

theorem var (S : System G A B) : S.Derives 1 S.diff id (fun _ y => y) := by
  refine ⟨fun _ _ _ => rfl,fun x => (one_smul ℤ x).symm,?_⟩
  intro k d a y u
  have r := (Form.var (S := S)).mul (Form.scalar u.commute u.symbol)
  have sum := (Form.scalar u.commute u.symbol).add r.lower
  simp only [add_zero] at sum
  refine ⟨_,sum,fun g => ?_⟩
  have prod : S.diff (g*k) = S.diff g + S.diff k + S.diff g*S.diff k := by
    unfold diff
    rw [map_mul]
    noncomm_ring
  rw [prod,u.factor,mul_add,← mul_assoc (S.diff g),((S.central_diff g).pow_left d).symm.eq,
    mul_assoc,add_assoc]

theorem mul (u : S.Derives i F f D) (v : S.Derives j H h E)
    (p : S.Form i F f) (q : S.Form j H h) :
    S.Derives (i+j) (fun g => F g * H g) (fun x => f x * h x)
      (fun x y => D x y * h x + f x * E x y) := by
  refine ⟨fun x y z => ?_,fun x => ?_,?_⟩
  · rw [u.add,v.add,add_mul,mul_add]
    abel
  · rw [u.euler,v.euler,smul_mul_assoc,mul_smul_comm,add_smul]
  intro k d a y w
  obtain ⟨U,r,ru⟩ := u.step w
  obtain ⟨V,s,sv⟩ := v.step w
  have a₁ := r.mul q
  have a₂ := p.mul s
  rw [show i-1+j = i+j-1 by omega] at a₁
  rw [show i+(j-1) = i+j-1 by omega] at a₂
  have sum := (a₁.add a₂).add ((r.mul s).parameter (i+j-1) w.pos)
  simp only [add_zero] at sum
  refine ⟨_,sum,fun g => ?_⟩
  rw [ru,sv,add_mul,mul_add,mul_add,← mul_assoc (F g),((p.central g).pow_left d).symm.eq,
    ← mul_assoc (S.t^d * U g) (S.t^d),mul_assoc (S.t^d) (U g) (S.t^d),
    ((r.central g).pow_left d).symm.eq]
  noncomm_ring

end Derives
end Engel.Graded.System
