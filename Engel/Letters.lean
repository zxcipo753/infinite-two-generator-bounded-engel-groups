module

public import Engel.Tables

@[expose] public section

namespace Engel
open Subgroup

variable {I L G M : Type} [Group G] [Group M] {c p : ℕ}

abbrev spanMarks (x : I → G) := closure (Set.range x)

def mark (x : I → G) (i : I) : spanMarks x := ⟨x i, subset_closure ⟨i,rfl⟩⟩

theorem mark_gen (x : I → G) : closure (Set.range (mark x)) = ⊤ := by
  apply map_injective (spanMarks x).subtype_injective
  rw [MonoidHom.map_closure, ← Set.range_comp, Subgroup.map_top, range_subtype]
  rfl

theorem mark_model (hist : History c p G) (x : I → G) [Finite (spanMarks x)]
    {T : L → I → I → Prop} {C : Set (Set I)} (hc : Cover T C)
    (ha : ∀ l, ∃ g : G, ∀ i j, T l i j → g * x i * g⁻¹ = x j) :
    Realization c p T C (mark x) :=
  tables hist hc (mark_gen x) (spanMarks x).subtype ha
    (fun _ _ => Set.injOn_of_injective (spanMarks x).subtype_injective)

theorem last_entry (n : ℕ) (z : ℕ → G) (u : G)
    (step : ∀ i, i < n → u * z i * u⁻¹ = z (i+1)) (he : e (z 0) u⁻¹ n = 1)
    (S : Subgroup G) (h : ∀ i, i < n → z i ∈ S) : z n ∈ S := by
  induction n generalizing z with
  | zero =>
    change z 0 = 1 at he
    rw [he]; exact S.one_mem
  | succ n ih =>
    let d := fun i => (z i)⁻¹ * z (i+1)
    have hd (i : ℕ) (hi : i < n) : u*d i*u⁻¹ = d (i+1) := by
      dsimp [d]
      rw [← step (i+1) (by omega), ← step i (by omega)]
      group
    have heq (i : ℕ) (hi : i ≤ n) : e (d 0) u⁻¹ i = e (z 0) u⁻¹ (i+1) := by
      induction i with
      | zero =>
        simp only [e, d, inv_inv]
        rw [← step 0 (by omega)]
        group
      | succ i hi' =>
        rw [e, hi' (by omega)]; rfl
    have hm := ih d hd ((heq n le_rfl).trans he)
      (fun i hi => S.mul_mem (S.inv_mem (h i (by omega))) (h _ (by omega)))
    have := S.mul_mem (h n (by omega)) hm
    simpa [d] using this

def orbit (g h : G) (i : ℕ) := (h^i)⁻¹ * g * h^i

theorem orbit_succ (g h : G) (i : ℕ) : h⁻¹ * orbit g h i * h = orbit g h (i+1) := by
  unfold orbit
  rw [pow_succ]
  group

def window (g h : G) (c i : ℕ) := orbit g h (min i (c+1))

def slide (c : ℕ) (_ : Unit) (i j : ℕ) : Prop := min i (c+1) + 1 = min j (c+1)

def windows (c : ℕ) := ({src (slide c ()), dst (slide c ())} : Set (Set ℕ))

theorem window_cover (c : ℕ) : Cover (slide c) (windows c) where
  covers i := by
    by_cases hi : i ≤ c
    · exact ⟨src (slide c ()), Set.mem_insert _ _, i+1, by unfold slide; omega⟩
    exact ⟨dst (slide c ()), Set.mem_insert_of_mem _ rfl, c, by unfold slide; omega⟩
  sides l D h := ⟨D,h,Or.inl (Set.Subset.refl _)⟩

/-- Lemma 4.1. Finiteness is required only for the c+2 displayed conjugates. -/
theorem one_letter (hist : History c p G) (g h : G) [Finite (spanMarks (window g h c))] :
    h ∈ normalizer (spanMarks (window g h c) : Set G) := by
  let x := window g h c
  let F := spanMarks x
  have act : ∀ l, ∃ a : G, ∀ i j, slide c l i j → a*x i*a⁻¹ = x j := by
    intro l
    refine ⟨h⁻¹,fun i j he => ?_⟩
    unfold slide at he
    dsimp only [x,window]
    rw [inv_inv, orbit_succ, he]
  obtain ⟨P,_,φ,hv,ha,hi⟩ := mark_model hist x (window_cover c) act
  obtain ⟨u,hu⟩ := ha ()
  let z := fun i => φ (mark x (i+1))
  let S : Subgroup F := closure (mark x '' Set.Icc 1 c)
  have hin : S ≤ closure (mark x '' dst (slide c ())) := by
    apply closure_mono
    apply Set.image_mono
    intro i hi'
    obtain ⟨h₁,h₂⟩ := hi'
    exact ⟨i-1,by unfold slide; omega⟩
  have hlast : z c ∈ S.map φ := by
    apply last_entry c z u
    · exact fun i hi' => hu _ _ (by unfold slide; omega)
    · exact (law_iff c).mpr (fun a b => W_class a b hv.2.1) _ _
    · intro i hi'
      exact mem_map_of_mem φ (subset_closure ⟨i+1,⟨by omega,by omega⟩,rfl⟩)
  obtain ⟨y,hy,he⟩ := hlast
  have hh : mark x (c+1) ∈ S := by
    have hi' := hi (dst (slide c ())) (Set.mem_insert_of_mem _ rfl)
    have hy' : y = mark x (c+1) := hi' (hin hy)
      (subset_closure ⟨c+1,⟨c,by unfold slide; omega⟩,rfl⟩) he
    exact hy' ▸ hy
  let K := F.comap (MulAut.conj h⁻¹).toMonoidHom
  have hearly (i : ℕ) (hi' : i ≤ c) : x i ∈ K := by
    change h⁻¹ * orbit g h (min i (c+1)) * (h⁻¹)⁻¹ ∈ F
    rw [inv_inv, orbit_succ]
    exact subset_closure ⟨i+1,by dsimp [x,window]; rw [min_eq_left (by omega), min_eq_left (by omega)]⟩
  have hle : S ≤ K.comap F.subtype := by
    rw [show S = closure _ from rfl, closure_le]
    rintro _ ⟨i,hi',rfl⟩
    exact hearly i hi'.2
  have hall : F ≤ K := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi' : i ≤ c
    · exact hearly i hi'
    have he' : x i = x (c+1) := by
      dsimp [x,window]; rw [min_eq_right (by omega),min_self]
    exact he'.symm ▸ (show x (c+1) ∈ K from hle hh)
  exact (normalizer (F : Set G)).inv_mem_iff.mp
    (normalizes_finite F h⁻¹ fun _ hx => hall hx)

end Engel
