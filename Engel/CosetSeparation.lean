module

public import Engel.PairPresentation

@[expose] public section

namespace Engel.NC
open Factors Subgroup SemidirectProduct
variable {s : Size}

theorem side_parity (b : Bool) (n : ℕ) (h : side b n = b) : Even n := by
  match n with
  | 0 => exact ⟨0,rfl⟩
  | 1 => cases b <;> contradiction
  | n+2 =>
    rw [side_next,side_next,Bool.not_not] at h
    exact (side_parity b n h).add (by decide : Even 2)

theorem fill_spelling (b : Bool) (f : ℕ → Cp s) (n : ℕ) (ne : ∀ i < n, f i ≠ 1) :
    ∃ ks : List ℕ, ks.length = n ∧ (∀ k ∈ ks, ¬ s.p ∣ k) ∧
      syllables s b ks = fill s (partialProd (fun i => inc (side b i) (f i)) n) := by
  induction n generalizing b f with
  | zero => exact ⟨[],rfl,by simp,by rw [syllables,partialProd,map_one]⟩
  | succ n ih =>
    obtain ⟨ks,len,red,word⟩ := ih (!b) (fun i => f (i+1)) (fun i hi => ne _ (by omega))
    refine ⟨(f 0).toAdd.val :: ks,by simp [len],?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · intro div
        have e := (ZMod.natCast_eq_zero_iff _ _).mpr div
        rw [ZMod.natCast_zmod_val] at e
        exact ne 0 (by omega) (Multiplicative.toAdd.injective e)
      exact red _ mem
    rw [syllables,word,partial_head,map_mul,fill_inc]
    rfl

theorem long_reduced {z : PairFree s} (cyc : CyclicWord z)
    {w : PairFree s} (fin : IsOfFinOrder w) (co : IsConj (fill s w) (fill s z)) :
    s.c < len z := by
  have := fin.finite_zpowers
  obtain ⟨g,i,inside⟩ := finite_factor (zpowers w)
  obtain ⟨a,eq⟩ := inside w (mem_zpowers w)
  have eq' := congrArg (fill s) eq
  rw [fill_inc,map_mul,map_mul,map_inv] at eq'
  obtain ⟨q,hq⟩ := isConj_iff.mp co
  obtain ⟨b,hb,f,ne,e⟩ := cyclic_spelling cyc
  obtain ⟨ks,sz,red,word⟩ := fill_spelling b f _ ne
  rw [e] at word
  by_contra! le
  let p := q*(fill s g)⁻¹
  apply separation s b ks (sz.symm ▸ cyc.1) (sz.symm ▸ le)
    (sz.symm ▸ side_parity _ _ hb) red p i
  have k := (zpowers (p * gen s i * p⁻¹)).pow_mem (mem_zpowers _) a.toAdd.val
  rw [word,← hq]
  have eqn : (p*gen s i*p⁻¹)^a.toAdd.val = q*fill s w*q⁻¹ := by
    rw [conj_pow]
    change p * port s i a * p⁻¹ = _
    rw [eq']
    unfold p
    group
  exact eqn ▸ k

theorem long_preimage {K : Type} [Group K] {α : Cp s →* MulAut K}
    {v w : PairE s α} (fin : IsOfFinOrder w) (ker : v*w⁻¹ ∈ (pairMap s α).ker)
    {z : PairFree s} (co : IsConj v.right z) (cyc : CyclicWord z) :
    s.c < len z := by
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one] at ker
  have e : fill s v.right = fill s w.right := congrArg SemidirectProduct.right ker
  have ht : IsOfFinOrder w.right := by
    obtain ⟨n,hn,pow⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩
    change (rightHom w)^n = 1
    rw [← map_pow,pow,map_one]
  apply long_reduced cyc ht
  rw [← e]
  exact Stage.conj_image (fill s) co

end Engel.NC
