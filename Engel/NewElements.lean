module

public import Engel.Extension
public import Engel.Axial

@[expose] public section

namespace Engel.NC
open SemidirectProduct Subgroup
variable (s : Size) {K : Type} [Group K] [Finite K] (α : Cp s →* MulAut K)

theorem axial_new : ∃ x : AxialQ s α, x^s.p = 1 ∧ ¬ Old (axialMap s α) {x} := by
  let b : Cp s := .ofAdd 1
  refine ⟨inr b,by rw [← map_pow,(cyclic_variety s).2.2,map_one],fun h => ?_⟩
  have e : b = 1 := (axial_designated s α _).mp h _ rfl
  exact one_ne_zero (show (1 : ZMod s.p) = 0 from congrArg Multiplicative.toAdd e)

theorem both_coordinates : Outside s (gen s false * gen s true) := by
  rintro _ ⟨i,u,rfl⟩ mem
  obtain ⟨n,e⟩ := nat_power s mem
  have h := congrArg (fun a => coef s a [!i]) e
  simp only [linear_pow,linear_conj] at h
  rw [linear,linear_gen,linear_gen,linear_gen] at h
  cases i <;> simp at h

theorem pair_new : ∃ x : PairQ s α, x^s.p = 1 ∧ ¬ Old (pairMap s α) {x} := by
  let a := gen s false * gen s true
  refine ⟨inr a,by rw [← map_pow,power,map_one],fun h => ?_⟩
  obtain ⟨x,hx,m⟩ := (pair_designated s α _).mp h
  exact both_coordinates s x hx (m _ rfl)

end Engel.NC

namespace Engel.Exterior.Apices
open Subgroup NC

variable {Y Z : Stage} {f : Y.G →* Z.G} {s U D : ℝ}
    {C : Exterior Y Z f s U} (P : C.Apices)

/-- One local quotient at a specified apex. The homomorphism j embeds
the local target into the ambient quotient, fixing the apex. -/
def Realizes (v : P.nodes) {E Q : Type} [Group E] [Group Q] (π : E →* Q) : Prop :=
  ∃ (e : ApexEmbedding f π) (j : Q →* Z.G), Function.Injective j ∧ e.inc.range = P.E v ∧
    (∀ x, f (e.inc x) = j (π x)) ∧ ∀ x, j x • v.val = v.val

def HasModel (v : P.nodes) (p : ℕ) : Prop :=
  ∃ (r : Size) (_ : r.p = p) (K : Type) (_ : Group K) (_ : Finite K)
    (α : Cp r →* MulAut K), P.Realizes v (axialMap r α) ∨ P.Realizes v (pairMap r α)

theorem transport_new (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (centers : C.Centers) (v : P.nodes)
    {E Q : Type} [Group E] [Group Q] {π : E →* Q} (real : P.Realizes v π)
    {p : ℕ} (new : ∃ x : Q, x^p = 1 ∧ ¬ Old π {x}) :
    ∃ b : Z.G, b • v.val = v.val ∧ b^p = 1 ∧ ¬ Old f {b} := by
  obtain ⟨e,j,inj,ran,eq,fix⟩ := real
  obtain ⟨x,hx,fresh⟩ := new
  refine ⟨j x,fix x,by rw [← map_pow,hx,map_one],fun old => fresh ?_⟩
  apply (e.local_iff j inj eq _).mp
  rw [ran,Set.image_singleton]
  exact (P.old_at_node hs seg hyp (by linarith) centers v _ (by rintro _ rfl; exact fix x)).mp old

theorem new_at (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (centers : C.Centers) (v : P.nodes)
    {p : ℕ} (model : P.HasModel v p) :
    ∃ b : Z.G, b • v.val = v.val ∧ b^p = 1 ∧ ¬ Old f {b} := by
  obtain ⟨r,rfl,K,_,_,α,h|h⟩ := model
  · exact P.transport_new hs seg hyp hd centers v h (axial_new r α)
  exact P.transport_new hs seg hyp hd centers v h (pair_new r α)

include P in
theorem reflect_conjugacy (hs : 0 < s) (seg : Z.Segments) (hyp : Hyperbolic Z.X D)
    (hd : D ≤ s) (centers : C.Centers) {a b : Y.G}
    (ha : IsOfFinOrder a) (hb : IsOfFinOrder b) (hc : IsConj (f a) (f b)) : IsConj a b := by
  obtain ⟨t,ht⟩ := isConj_iff.mp hc
  obtain ⟨w,hw⟩ := C.marked centers (P.small_mark hs seg hyp (by linarith) centers)
    _ _ ha.finite_zpowers hb.finite_zpowers t
  exact isConj_iff.mpr ⟨w,hw a (mem_zpowers _) b (mem_zpowers _) ht⟩

end Engel.Exterior.Apices
