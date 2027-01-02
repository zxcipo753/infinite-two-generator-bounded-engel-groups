module

public import Engel.CentralExtension

@[expose] public section

namespace Engel.Local
variable {𝕜 : Type} [Field 𝕜] {L : Type} [LieRing L] [LieAlgebra 𝕜 L]

def line (a : Bool → L) : ℕ → Set L
  | 0 => Set.range a
  | n+1 => {z | ∃ y ∈ line a n, ∃ i, z = ⁅y,a i⁆}

theorem finite_line (a : Bool → L) (n : ℕ) : (line a n).Finite := by
  induction n with
  | zero => exact Set.finite_range _
  | succ n ih =>
    apply ((ih.prod (Set.finite_univ (α := Bool))).image (fun t => ⁅t.1,a t.2⁆)).subset
    rintro _ ⟨y,hy,i,rfl⟩
    exact ⟨(y,i),⟨hy,Set.mem_univ _⟩,rfl⟩

def Generates (𝕜 : Type) [Field 𝕜] [LieAlgebra 𝕜 L] (a : Bool → L) : Prop :=
  ∀ K : LieSubalgebra 𝕜 L, (∀ i, a i ∈ K) → ∀ x, x ∈ K

def survives (a : Bool → L) (N : LieIdeal 𝕜 L) :=
  ∀ n, ¬ line a n ⊆ N

theorem maximal_survives {a : Bool → L}
    (bad : survives a (⊥ : LieIdeal 𝕜 L)) :
    ∃ M : LieIdeal 𝕜 L, Maximal (survives a) M := by
  have chain : ∀ C ⊆ {I : LieIdeal 𝕜 L | survives a I}, IsChain (· ≤ ·) C →
      ∀ y ∈ C, ∃ U, survives a U ∧ ∀ z ∈ C, z ≤ U := by
    intro C sub ch y hy
    obtain ⟨I,b,f⟩ := chain_bound C ch ⟨y,hy⟩
    refine ⟨I,?_,b⟩
    intro n le
    obtain ⟨M,m,s⟩ := f _ (finite_line a n) le
    exact (show survives a M from sub m) n s
  obtain ⟨M,_,m⟩ := zorn_le_nonempty₀ _ chain ⊥ bad
  exact ⟨M,m⟩

theorem commute_all {a : Bool → L} (gen : Generates 𝕜 a) {N : LieIdeal 𝕜 L}
    {x : L} (h : ∀ i, ⁅a i,x⁆ ∈ N) (y : L) : ⁅y,x⁆ ∈ N := by
  let K : LieSubalgebra 𝕜 L :=
    { carrier := {z | ⁅z,x⁆ ∈ N}
      zero_mem' := by simp
      add_mem' := fun {u v} hu hv => by
        change ⁅u+v,x⁆ ∈ N
        rw [add_lie]; exact add_mem hu hv
      smul_mem' := fun t u hu => by
        change ⁅t • u,x⁆ ∈ N
        rw [smul_lie]; exact N.smul_mem _ hu
      lie_mem' := fun {u v} hu hv => by
        change ⁅⁅u,v⁆,x⁆ ∈ N
        rw [lie_lie]; exact sub_mem (N.lie_mem hv) (N.lie_mem hu) }
  exact gen K h y

theorem top_of_active {p : ℕ} {a : Bool → L} (gen : Generates 𝕜 a)
    (nil : ∀ x y : L, (fun v => ⁅x,v⁆)^[p-1] y = 0)
    {N : LieIdeal 𝕜 L} (max : Maximal Active N) {n} (le : line a n ⊆ N) :
    ∀ y, y ∈ N := by
  induction n with
  | zero => exact gen (LieIdeal.toLieSubalgebra _ _ N) (fun i => le ⟨i,rfl⟩)
  | succ n ih =>
    apply ih
    intro x hx
    apply no_extension max (nil x)
    apply commute_all gen
    intro i
    rw [← lie_skew]
    exact neg_mem (le ⟨x,hx,i,rfl⟩)

end Engel.Local
