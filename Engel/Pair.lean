module

public import Engel.Cyclic
public import Engel.FreeFactors
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

namespace Engel.NC
open Factors Subgroup SemidirectProduct

variable (s : Size)
abbrev Cp (s : Size) := Multiplicative (ZMod s.p)
abbrev PairFree (s : Size) := Factors.Star (Cp s)

instance primeSize : Fact s.p.Prime := ⟨s.prime⟩

def degree : U s →* Cp s where
  toFun u := .ofAdd (coef s u [false] + coef s u [true])
  map_one' := by rw [identity,identity,zero_add]; rfl
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change coef s (u*v) [false] + coef s (u*v) [true] = (_ + _) + (_ + _)
    rw [linear,linear]
    abel

def port (i : Bool) : Cp s →* U s where
  toFun x := gen s i ^ x.toAdd.val
  map_one' := by change gen s i ^ (0 : ZMod s.p).val = 1; simp
  map_mul' x y := by
    change gen s i ^ (x.toAdd + y.toAdd).val = _
    rw [ZMod.val_add,← pow_add]
    simpa only [gen_order] using pow_mod_orderOf (gen s i) (x.toAdd.val + y.toAdd.val)

theorem port_coef (i j : Bool) (x : Cp s) :
    coef s (port s i x) [j] = if j = i then x.toAdd else 0 := by
  change coef s (gen s i ^ x.toAdd.val) [j] = _
  rw [linear_pow,linear_gen,ZMod.natCast_zmod_val]
  split <;> simp

theorem degree_port (i : Bool) (x : Cp s) : degree s (port s i x) = x := by
  apply Multiplicative.toAdd.injective
  change coef s (port s i x) [false] + coef s (port s i x) [true] = _
  cases i <;> simp [port_coef]

def fill : PairFree s →* U s := Monoid.CoprodI.lift (M := fun _ : Bool => Cp s) (port s)

theorem fill_inc (i : Bool) (x : Cp s) : fill s (inc i x) = port s i x :=
  Monoid.CoprodI.lift_of (M := fun _ : Bool => Cp s) (port s) (i := i) x

theorem fill_gen (i : Bool) : fill s (inc i (.ofAdd 1)) = gen s i := by
  rw [fill_inc]
  change gen s i ^ (1 : ZMod s.p).val = _
  rw [ZMod.val_one,pow_one]

theorem fill_onto : Function.Surjective (fill s) := by
  intro u
  apply NC.induction s _ _ _ u
  · exact ⟨1,map_one _⟩
  rintro i v ⟨w,rfl⟩
  exact ⟨_,(map_mul (fill s) _ w).trans (congrArg (· * fill s w) (fill_gen s i))⟩

/-- A transport between standard factors can only identify equal
syllables of the same type, except for the common identity. -/
theorem standard {i j : Bool} {x y : Cp s} {q : U s}
    (h : q * port s i x = port s j y * q) :
    x = y ∧ (i = j ∨ x = 1) := by
  have he := congrArg (degree s) h
  rw [map_mul,map_mul,degree_port,degree_port,mul_comm,mul_right_cancel_iff] at he
  refine ⟨he,?_⟩
  by_cases hij : i = j
  · exact Or.inl hij
  have hc := congrArg (fun u => coef s u [i]) (mul_inv_eq_iff_eq_mul.mpr h)
  simp only [linear_conj,port_coef,ite_eq_right hij] at hc
  exact Or.inr (Multiplicative.toAdd.injective hc)

variable {K : Type} [Group K] (α : Cp s →* MulAut K)

abbrev PairQ := SemidirectProduct K (U s) (α.comp (degree s))
abbrev PairE := SemidirectProduct K (PairFree s) ((α.comp (degree s)).comp (fill s))

def pairMap : PairE s α →* PairQ s α :=
  SemidirectProduct.map (MonoidHom.id K) (fill s) (fun _ => rfl)

theorem pair_onto : Function.Surjective (pairMap s α) := by
  rintro ⟨k,u⟩
  obtain ⟨w,rfl⟩ := fill_onto s u
  exact ⟨⟨k,w⟩,rfl⟩

theorem locate (F : Subgroup (PairE s α)) [Finite F] :
    ∃ (g : PairE s α) (i : Bool),
      ∀ x ∈ F, (g*x*g⁻¹).right ∈ (inc (C := Cp s) i).range := by
  let r : PairE s α →* PairFree s := rightHom
  have : Finite (F.map r) := ((Set.finite_coe_iff.mp (inferInstance : Finite F)).image _).to_subtype
  obtain ⟨g,i,h⟩ := finite_factor (F.map r)
  exact ⟨⟨1,g⟩,i,fun x hx => h _ (mem_map_of_mem _ hx)⟩

theorem standard_lift (q : PairQ s α) (i j : Bool) :
    ∃ g : PairE s α, ∀ x y : PairE s α,
      x.right ∈ (inc (C := Cp s) i).range → y.right ∈ (inc (C := Cp s) j).range →
      q * pairMap s α x = pairMap s α y * q → g*x = y*g := by
  let d := degree s q.right
  refine ⟨⟨q.left,inc i d⟩,?_⟩
  rintro ⟨k,u⟩ ⟨l,v⟩ hx hy e
  obtain ⟨a,rfl⟩ := (show u ∈ (inc (C := Cp s) i).range from hx)
  obtain ⟨b,rfl⟩ := (show v ∈ (inc (C := Cp s) j).range from hy)
  have h := congrArg SemidirectProduct.right e
  change q.right * fill s (inc i a) = fill s (inc j b) * q.right at h
  rw [fill_inc,fill_inc] at h
  obtain ⟨rfl,eq⟩ := standard s h
  apply SemidirectProduct.ext
  · have he := congrArg SemidirectProduct.left e
    change q.left * α (degree s q.right) k = l * α (degree s (fill s (inc j a))) q.left at he
    change q.left * α (degree s (fill s (inc i d))) k = l * α (degree s (fill s (inc j a))) q.left
    rw [fill_inc,degree_port]
    exact he
  · change inc i d * inc i a = inc j a * inc i d
    rcases eq with rfl|rfl
    · rw [← map_mul,← map_mul,mul_comm]
    simp

end Engel.NC
