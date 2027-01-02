module

public import Engel.CentralTests

@[expose] public section

namespace Engel
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] {A : Subgroup G} [norm : A.Normal] {x y t : G} {k n : ℕ}

theorem difference_mem (hx : x ∈ A) (t : G) : e x t 1 ∈ A := by
  simpa only [e,mul_assoc,inv_inv] using A.mul_mem (A.inv_mem hx) (norm.conj_mem x hx t⁻¹)

theorem difference_zero : e x t 1 = 1 ↔ x ∈ centralizer {t} := by
  rw [e,e,← mul_inv_rev,mul_assoc,inv_mul_eq_one,mem_centralizer_singleton_iff,eq_comm]

theorem difference_mul (ab : A ≤ centralizer (A : Set G)) (hx : x ∈ A) (hy : y ∈ A)
    (t : G) : e (x*y) t 1 = e x t 1 * e y t 1 := by
  have m := mem_centralizer_iff.mp (ab (difference_mem hx t)) y⁻¹ (A.inv_mem hy)
  calc
    _ = y⁻¹ * e x t 1 * (t⁻¹*y*t) := by simp only [e]; group
    _ = _ := by rw [m]; simp only [e]; group

/-- If t acts centrally on A, its difference operator commutes
with conjugation by every group element. -/
theorem difference_conj (hx : x ∈ A)
    (ct : ∀ g : G, ⁅t⁻¹,g⁆ ∈ centralizer (A : Set G)) (g : G) :
    e (g*x*g⁻¹) t 1 = g * e x t 1 * g⁻¹ := by
  let u := g*t⁻¹
  have cm := mem_centralizer_iff.mp (ct g) _ (norm.conj_mem x hx u)
  have eq : t⁻¹ * (g*x*g⁻¹) * t = u*x*u⁻¹ := by
    calc
      _ = ⁅t⁻¹,g⁆ * (u*x*u⁻¹) * ⁅t⁻¹,g⁆⁻¹ := by rw [commutatorElement_def]; unfold u; group
      _ = _ := by rw [← cm,mul_inv_cancel_right]
  simp only [e]
  rw [mul_assoc _ t⁻¹, mul_assoc,eq]
  unfold u
  group

theorem difference_comm (ab : A ≤ centralizer (A : Set G)) (hx : x ∈ A)
    (ct : ∀ g : G, ⁅t⁻¹,g⁆ ∈ centralizer (A : Set G)) (g : G) :
    e ⁅x,g⁆ t 1 = ⁅e x t 1,g⁆ := by
  have hi : e x⁻¹ t 1 = (e x t 1)⁻¹ := by
    have h := difference_mul ab hx (A.inv_mem hx) t
    rw [mul_inv_cancel,show e (1:G) t 1 = 1 by simp [e]] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  rw [commutatorElement_def,mul_assoc x g,mul_assoc x,
    difference_mul ab hx (norm.conj_mem _ (A.inv_mem hx) g),
    difference_conj (A.inv_mem hx) ct,hi,commutatorElement_def]
  group

theorem fixed_normal (ct : ∀ g : G, ⁅t⁻¹,g⁆ ∈ centralizer (A : Set G)) :
    (A ⊓ centralizer {t} : Subgroup G).Normal := by
  constructor
  intro x hx g
  refine ⟨norm.conj_mem _ hx.1 _,difference_zero.mp ?_⟩
  rw [difference_conj hx.1 ct,difference_zero.mpr hx.2,mul_one,mul_inv_cancel]

theorem fixed_layers (ab : A ≤ centralizer (A : Set G))
    (ct : ∀ g : G, ⁅t⁻¹,g⁆ ∈ centralizer (A : Set G))
    (fixed : A ⊓ centralizer {t} ≤ upperCentralSeries G n)
    (m : ℕ) (hx : x ∈ A) (small : e x t 1 ∈ upperCentralSeries G m) :
    x ∈ upperCentralSeries G (n+m) := by
  induction m generalizing x with
  | zero => exact fixed ⟨hx,difference_zero.mp (mem_bot.mp small)⟩
  | succ m ih =>
    apply mem_upperCentralSeries_succ_iff.mpr
    intro g
    apply ih
    · rw [commutatorElement_def,mul_assoc x g,mul_assoc x]
      exact A.mul_mem hx (norm.conj_mem _ (A.inv_mem hx) _)
    rw [difference_comm ab hx ct]
    exact mem_upperCentralSeries_succ_iff.mp small g

/-- A central action on an abelian section is controlled by the fixed
subgroup. Each use of the Engel law costs at most n central layers. -/
theorem fixed_bound (law : Law k G) (ab : A ≤ centralizer (A : Set G))
    (ct : ∀ g : G, ⁅t⁻¹,g⁆ ∈ centralizer (A : Set G))
    (fixed : A ⊓ centralizer {t} ≤ upperCentralSeries G n) :
    A ≤ upperCentralSeries G (n*k) := by
  have aux (i : ℕ) (x : G) (hx : x ∈ A) (hi : e x t i = 1) :
      x ∈ upperCentralSeries G (n*i) := by
    induction i generalizing x with
    | zero => rw [e] at hi; simp [hi]
    | succ i ih =>
      have shift (j : ℕ) : e (e x t 1) t j = e x t (j+1) := by
        induction j with
        | zero => rfl
        | succ j hj => rw [e,hj]; rfl
      rw [Nat.mul_succ,Nat.add_comm]
      exact fixed_layers ab ct fixed _ hx (ih _ (difference_mem hx t) ((shift i).trans hi))
  exact fun x hx => aux k x hx (law x t)

end Engel
