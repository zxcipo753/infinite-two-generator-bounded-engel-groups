module

public import Engel.MixedTranslate

@[expose] public section

namespace Engel.Stage
open Bounds Subgroup NC Real
variable {Y : Stage} {u : ℕ} {σ : Size} {E : Subgroup Y.G}

theorem model_free {A B : Type} [Group A] [Group B] (i : A →* Y.G) (inj : Function.Injective i)
    (q : A →* B) (emb : ∀ H : Subgroup A, Finite H → Set.InjOn q H)
    (g : Y.G) (hg : g ∈ q.ker.map i) (ne : g ≠ 1) : ¬ IsOfFinOrder g := by
  obtain ⟨a,ha,rfl⟩ := hg
  intro fin
  obtain ⟨n,hn,p⟩ := isOfFinOrder_iff_pow_eq_one.mp fin
  have t := isOfFinOrder_iff_pow_eq_one.mpr
    (show ∃ k : ℕ, 0 < k ∧ a^k = 1 from ⟨n,hn,inj (by rw [map_pow,p,map_one])⟩)
  have e : a = 1 := emb _ t.finite_zpowers (mem_zpowers a) (one_mem _)
    ((MonoidHom.mem_ker.mp ha).trans (map_one q).symm)
  exact ne (by rw [e,map_one])

theorem selected_displacement (ret : Y.PairData u σ) (geo : Geometry Y) (cls : σ.c = c u) :
    Y.DisplacementBound (2*10^31+10^6*10^8) (2000*(L u:ℝ)) := by
  have := geo.proper
  have := geo.discrete
  have bd := geometric_displacement geo.cover geo.segments geo.hyperbolic (by norm_num)
    ret.history (odd σ) (by norm_num) (by positivity) ret.displacement
    (by norm_num : (0:ℝ) ≤ 2*10^31+10^6*10^8)
  obtain ⟨test,_,cap⟩ := pair_margins u
  have len : unitLength u ≤ L u := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
  intro S h x y mv
  have sm := bd S h x y mv
  rw [cls] at sm
  have e := mul_le_mul_of_nonneg_left (show (2:ℝ)*10^31+10^6*10^8+10^15 ≤ 3*pairTest u+10^15
    by linarith) (by positivity : 0 ≤ 100*((c u:ℝ)+12))
  linarith [Nat.cast_nonneg (α := ℝ) (L u)]

/-- The additional L is used only for the mixed comparison. -/
noncomputable def padded (u : ℕ) : ℝ := (L u:ℝ) + (L u:ℝ)/2000

theorem padded_eq (u : ℕ) : 2000*padded u = 2001*(L u:ℝ) := by unfold padded; ring

structure PairGeometry (Y : Stage) (u : ℕ) : Prop where
  compare : Y.PairComparison u
  directed : ∀ E ∈ MaxPairs (Y.pairsAt u), Y.DirectedTest E

theorem PairGeometry.separate (p : Y.PairGeometry u) (geo : Geometry Y)
    (ret : Y.PairData u σ) (cls : σ.c = c u)
    {B : Subgroup Y.G} (he : E ∈ Y.selected u) (hb : B ∈ Y.selected u) (ne : E ≠ B) :
    ¬ Y.LargeOverlap (10^8) (padded u) (Y.orbitHull (10^8) E) (Y.orbitHull (10^8) B) := by
  have := geo.proper
  have := geo.discrete
  have cnd := comparison_candidates geo ret cls p.compare
  rintro ⟨x,y,far,hx,ix,hy,iy⟩
  rw [padded_eq] at far
  have f : 2000*(L u:ℝ) < dist x y := by linarith [cnd.positive]
  have m : (5:ℝ)*10^8 ≤ 20000*10^8 := by norm_num
  rcases he with h|h <;> rcases hb with k|k
  · exact cnd.maximal_separated _ h _ k ne ⟨x,y,f,hx,ix,hy,iy⟩
  · exact far.not_ge (mixed_translate geo cnd h (p.directed _ h) k hx hy (ix.trans m) (iy.trans m))
  · exact far.not_ge (mixed_translate geo cnd k (p.directed _ k) h ix iy (hx.trans m) (hy.trans m))
  exact f.not_ge (axial_overlap geo.cover geo.segments geo.hyperbolic (by norm_num)
    (selected_displacement ret geo cls) h k ne hx hy ix iy)

theorem PairGeometry.domain (p : Y.PairGeometry u) (geo : Geometry Y)
    (ret : Y.PairData u σ) (cls : σ.c = c u) (he : E ∈ Y.selected u) :
    Y.BoundedDomain E (Y.orbitHull (10^8) E) := by
  have := geo.proper
  have := geo.discrete
  have cnd := comparison_candidates geo ret cls p.compare
  obtain ⟨_,pos,a,m,st⟩ := selected_spectrum cnd he
  obtain ⟨γ,ax⟩ := axis_exists geo.cover geo.segments geo.hyperbolic (by norm_num)
    (stable_infinite st pos)
  have pad : 0 < padded u := by unfold padded; linarith [cnd.positive]
  apply packing_domain geo.cover (by norm_num) pad ⟨_,ax.in_core m 0⟩
  intro g overlap
  apply (selected_stabilizer cnd geo p.directed he g).mp
  rw [← orbit_hull_image] at overlap ⊢
  have eq : E = E.map (MulAut.conj g).toMonoidHom := by
    by_contra ne
    exact p.separate geo ret cls he (selected_invariant cnd he g) ne overlap
  exact congrArg (Y.orbitHull (10^8)) eq.symm

end Engel.Stage

namespace Engel.PositiveStage
open Bounds Stage Subgroup NC Real
variable {σ : Size} {u : ℕ} (T : PositiveStage u (blocks u) σ)

structure KernelOn (E N : Subgroup T.Y.G) : Prop where
  sub : N ≤ E
  domain : T.Y.BoundedDomain N (T.Y.orbitHull (10^8) E)
  floor : ∀ g ∈ N, g ≠ 1 → ∀ x, (invEps u:ℝ)*(10*π*sinh (10^35)) ≤ T.Y.disp g x
  chosen : ∀ (C : Cone.Family T.Y (invEps u) (10^35)) (W : C.Index), C.E W = E →
    C.N W = N → Cone.Family.Chosen T C W

theorem kernel_exists (cls : σ.c = c u) (hp : P u < σ.p) (rounding : sinh (10^35) ≤ (u:ℝ))
    (p : T.Y.PairGeometry u) (E : Subgroup T.Y.G) (he : E ∈ T.Y.selected u) :
    ∃ N, T.KernelOn E N := by
  have dom := p.domain T.geom (pair_data T.retained) cls he
  rcases he with h|h
  · obtain ⟨a,b,x,y,l,r,bridge,_,rfl⟩ := h.1
    let ret := pair_data T.retained
    obtain ⟨e⟩ := bridge.presentation T.geom ret cls
    have eq := bridge.range_eq T.geom ret e
    rw [← eq] at dom ⊢
    have := bridge.kernel_finite T.geom ret
    have := (pair_variety σ e.α (axial_variety σ T.retained.history _ _ e.norm e.α e.action)).1
    have sub : (pairMap σ e.α).ker.map e.i ≤ e.i.range := by
      rintro _ ⟨v,_,rfl⟩
      exact ⟨v,rfl⟩
    refine ⟨_,⟨sub,BoundedDomain.kernel e.i (pairMap σ e.α) dom,?_,?_⟩⟩
    · intro g hg ne z
      have inf := model_free e.i e.injective (pairMap σ e.α) (fun H _ => pair_embeds σ e.α H) g hg ne
      obtain ⟨t,st,le⟩ := bridge.long_coset T.geom ret e cls rounding g (by
        obtain ⟨w,_,rfl⟩ := hg; exact ⟨w,rfl⟩) inf 1 (one_mem _) (by simp) (by simpa using hg)
      exact le.trans (stable_le st z)
    intro C W im k
    exact Or.inr ⟨a,b,x,y,l,r,bridge,e,im.symm,k⟩
  obtain ⟨e⟩ := axial_input T.geom T.retained.history h
  have := e.finite
  have := (axial_variety σ T.retained.history _ _ e.norm e.α e.action).1
  have sub : AxialModel.N e ≤ E := by
    apply le_trans _ e.im.le
    rintro _ ⟨v,_,rfl⟩
    exact ⟨v,rfl⟩
  refine ⟨AxialModel.N e,sub,?_,?_,?_⟩
  · apply BoundedDomain.kernel e.i (axialMap σ e.α)
    rw [e.im]; exact dom
  · intro g hg ne z
    have inf := model_free e.i e.inj (axialMap σ e.α) (fun H _ => axial_embeds σ e.α H) g hg ne
    obtain ⟨t,st,le⟩ := AxialModel.long_coset e hp.le rounding T.length g (sub hg) inf
      1 (one_mem _) (by simp) (by simpa using hg)
    exact le.trans (stable_le st z)
  intro C W im k
  subst E
  exact Or.inl ⟨e,k⟩

end Engel.PositiveStage
