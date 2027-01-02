module

public import Engel.Ports

@[expose] public section

namespace Engel
open Subgroup
variable {G H T : Type} [Group G] [Group H] [Group T] {c p : ℕ}

theorem class_map (f : G →* H) (h : (⊤ : Subgroup H).lowerCentralSeries c = ⊥)
    {x : G} (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries c) : f x = 1 := by
  have l : ((⊤ : Subgroup G).lowerCentralSeries c).map f ≤ ⊥ := by
    rw [map_lowerCentralSeries,← h]
    exact lowerCentralSeries_mono c le_top
  exact mem_bot.mp (l (mem_map_of_mem f hx))

theorem variety_embed (f : G →* H) (g : G →* T)
    (inj : ∀ x y, f x = f y → g x = g y → x = y) (h : V c p H) (t : V c p T) :
    V c p G := by
  have := h.1
  have := t.1
  refine ⟨Finite.of_injective (fun x => (f x,g x)) (fun x y e =>
    inj _ _ (congrArg Prod.fst e) (congrArg Prod.snd e)),eq_bot_iff.mpr ?_,?_⟩
  · intro x hx
    exact mem_bot.mpr (inj _ _ ((class_map f h.2.1 hx).trans (map_one _).symm)
      ((class_map g t.2.1 hx).trans (map_one _).symm))
  intro x
  exact inj _ _ (by rw [map_pow,h.2.2,map_one]) (by rw [map_pow,t.2.2,map_one])

theorem variety_sub (F Q : Subgroup G) (le : F ≤ Q) (h : V c p Q) : V c p F :=
  variety_embed (inclusion le) (inclusion le) (fun _ _ e _ => inclusion_injective le e) h h

theorem variety_image (F : Subgroup H) (f : H →* G) (h : V c p F) : V c p (F.map f) := by
  let q := f.subgroupMap F
  have hq := f.subgroupMap_surjective F
  have := h.1
  refine ⟨Finite.of_surjective q hq,?_,?_⟩
  · have e := congrArg (Subgroup.map q) h.2.1
    rwa [map_lowerCentralSeries,Subgroup.map_top,MonoidHom.range_eq_top.mpr hq,Subgroup.map_bot] at e
  intro x
  obtain ⟨y,rfl⟩ := hq x
  rw [← map_pow,h.2.2,map_one]

theorem history_variety (hist : History c p G) (F : Subgroup G) (fin : Finite F) : V c p F := by
  cases hist with
  | start tf =>
    have : Subsingleton F := ⟨fun x y =>
      Subtype.ext ((free_finite_trivial tf F x).trans (free_finite_trivial tf F y).symm)⟩
    exact ⟨fin,Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
  | next _ _ st => exact st.finite_groups _ fin

namespace NC
open SemidirectProduct
variable (s : Size) {K : Type} [Group K] (α : Cp s →* MulAut K)

def foldPair : PairQ s α →* AxialQ s α :=
  SemidirectProduct.map (MonoidHom.id K) (degree s) (fun _ => rfl)

theorem pair_variety (hv : V s.c s.p (AxialQ s α)) : V s.c s.p (PairQ s α) :=
  variety_embed (foldPair s α) rightHom (fun _ _ e h =>
    SemidirectProduct.ext (congrArg (fun q : AxialQ s α => q.left) e) h) hv (variety s)

def retract : PairQ s α →* PairQ s α :=
  SemidirectProduct.map (MonoidHom.id K) ((port s false).comp (degree s)) (fun g => by
    ext k
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MonoidHom.id_apply,degree_port])

theorem retract_gen (i : Bool) :
    retract s α (inr (gen s i)) = inr (gen s false) := by
  rw [← fill_gen s i,← fill_gen s false,fill_inc,fill_inc]
  exact SemidirectProduct.ext rfl (congrArg (port s false) (degree_port s i _))

theorem retract_old [Finite K] : Old (pairMap s α) (Set.range (retract s α)) := by
  apply (pair_designated s α _).mpr
  refine ⟨gen s false,⟨false,1,by simp⟩,?_⟩
  rintro _ ⟨u,rfl⟩
  exact npow_mem_zpowers _ ((degree s u.right).toAdd.val)

theorem retract_conj [Finite K] (j : PairQ s α →* G) (w : G)
    (fixed : ∀ x : K, w*j (inl x)*w⁻¹ = j (inl x))
    (switch : w*j (inr (gen s true))*w⁻¹ = j (inr (gen s false)))
    (A : Set (PairQ s α)) (old : Old (pairMap s α) A) :
    ∃ g : G, ∀ x ∈ A, j (retract s α x) = g*j x*g⁻¹ := by
  obtain ⟨_,⟨i,t,rfl⟩,h⟩ := (pair_designated s α A).mp old
  let u : PairQ s α := inr t
  let v := if i then w else 1
  have sw : j (retract s α (inr (gen s i))) = MulAut.conj v (j (inr (gen s i))) := by
    rw [retract_gen]
    cases i <;> simp [v, switch]
  have base (x : K) : j (retract s α (inl x)) = MulAut.conj v (j (inl x)) := by
    have e : retract s α (inl x) = inl x := by rw [retract,SemidirectProduct.map_inl]; rfl
    rw [e]
    cases i <;> simp [v, fixed]
  refine ⟨j (retract s α u)*v*(j u)⁻¹,fun x hx => ?_⟩
  obtain ⟨n,hn⟩ := nat_power s (h _ hx)
  let y := u⁻¹*x*u
  have right : y.right = gen s i ^ n := by
    change t⁻¹*x.right*t = _
    rw [← hn,conj_pow]; group
  have hy : j (retract s α y) = MulAut.conj v (j y) := by
    rw [← inl_left_mul_inr_right y,right,map_pow,map_mul,map_pow,map_mul,base,
      map_pow,sw,map_mul,map_pow,map_mul,map_pow]
  rw [MulAut.conj_apply] at hy
  calc
    _ = j (retract s α (u*y*u⁻¹)) := by unfold y; group
    _ = _ := by rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,hy]; unfold y
                rw [map_mul,map_mul,map_inv]; group

end NC
end Engel
