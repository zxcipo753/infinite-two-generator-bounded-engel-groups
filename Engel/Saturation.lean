module
public import Engel.Reflected

@[expose] public section

namespace Engel
open Subgroup
variable {G P : Type} [Group G] [Group P] {c p n : ℕ}

/-- The reversed half is tested in forward coordinates from the terminal
vertex. At depth zero the path is the single letter b. -/
def prefixTest (F : Subgroup G) (a b : G) : ℕ → Subgroup G
  | 0 => F ⊓ F.comap (MulAut.conj b⁻¹).toMonoidHom
  | k+1 => prefixTest F a b k ⊓
      (prefixTest F a b k).comap (MulAut.conj (W a b (k+1))⁻¹).toMonoidHom

theorem test_succ (F : Subgroup G) (a b t : G) (k : ℕ) :
    t ∈ prefixTest F a b (k+1) ↔
      t ∈ prefixTest F a b k ∧ right t (W a b (k+1)) ∈ prefixTest F a b k := by
  simp only [prefixTest,mem_inf,mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,right]

theorem test_anti (F : Subgroup G) (a b : G) : Antitone (prefixTest F a b) := by
  exact antitone_nat_of_succ_le fun i t h => ((test_succ F a b t i).mp h).1

theorem test_marks (F : Subgroup G) (a b t : G) (k : ℕ) :
    t ∈ prefixTest F a b (k+1) ↔ ∀ i, pos a b t k i ∈ F := by
  induction k generalizing t with
  | zero =>
    have z (u : G) : u ∈ prefixTest F a b 0 ↔ u ∈ F ∧ right u b ∈ F := by
      simp only [prefixTest,mem_inf,mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv,right]
    rw [test_succ,z,z]
    have eq : right t (W a b 1) = right (right (right t b) a) b⁻¹ := by
      simp only [W,right]; group
    have eq' : right (right t (W a b 1)) b = right (right t b) a := by
      rw [eq]; unfold right; group
    rw [eq',eq]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ ⟨d,u,v⟩
      cases u <;> cases v
      · exact h₁
      · exact h₃
      · exact h₂
      · exact h₄
    · intro h
      exact ⟨⟨h (Fin.elim0,false,false),h (Fin.elim0,true,false)⟩,
        h (Fin.elim0,false,true),h (Fin.elim0,true,true)⟩
  | succ k ih =>
    rw [test_succ,ih,ih]
    constructor
    · rintro ⟨h₁,h₂⟩ ⟨d,w⟩
      rw [← Fin.cons_self_tail d,half_pos a b t k (d 0) (Fin.tail d,w)]
      cases d 0
      · exact h₁ _
      · exact h₂ _
    · intro h
      constructor
      · intro i
        simpa only [half_pos a b t k false i,Bool.false_eq_true,ite_false] using
          h (Fin.cons false i.1,i.2)
      · intro i
        simpa only [half_pos a b t k true i,ite_true] using h (Fin.cons true i.1,i.2)

namespace Saturation

/-- Either orientation of a copy gives the same forward table. An
address choosing the reversed half i times starts at height i in
the model, because every enclosing word has value A. -/
theorem copies (a b t : G) (A B T : P) (k n i : ℕ)
    (h : W A B (k+1) = A) (hi : i ≤ n) :
    ∃ (x : G) (ι : Position k → Position (k+n)),
      (∀ j, (ι j).2 = j.2) ∧
      (∀ j, pos a b t (k+n) (ι j) = pos a b x k j) ∧
      (∀ j, pos A B T (k+n) (ι j) = pos A B (orbit T A i) k j) := by
  induction n generalizing t T i with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact ⟨t,id,fun _ => rfl,fun _ => rfl,fun j => by simp [orbit]⟩
  | succ n ih =>
    have aux (v : Bool) (m : ℕ) (hm : m ≤ n)
        (he : orbit (if v then right T (W A B (k+n+2)) else T) A m = orbit T A i) :
        ∃ (x : G) (ι : Position k → Position (k+(n+1))),
          (∀ j, (ι j).2 = j.2) ∧
          (∀ j, pos a b t (k+(n+1)) (ι j) = pos a b x k j) ∧
          (∀ j, pos A B T (k+(n+1)) (ι j) = pos A B (orbit T A i) k j) := by
      obtain ⟨x,f,hf,hg,hp⟩ := ih (if v then right t (W a b (k+n+2)) else t)
        (if v then right T (W A B (k+n+2)) else T) m hm
      refine ⟨x,fun j => (Fin.cons v (f j).1,(f j).2),hf,fun j => ?_,fun j => ?_⟩
      · exact (half_pos a b t (k+n) v (f j)).trans (hg j)
      · rw [← he]
        exact (half_pos A B T (k+n) v (f j)).trans (hp j)
    cases i with
    | zero => exact aux false 0 (Nat.zero_le _) rfl
    | succ i =>
      apply aux true i (by omega)
      rw [ite_eq_left rfl, W_persist h (show k+1 ≤ k+n+2 by omega)]
      unfold right orbit
      rw [pow_succ']
      group

theorem endpoints (k : ℕ) : ∃ l r : Position (k+1),
    l.2 = (false,false) ∧ r.2 = (false,false) ∧
    ∀ (H : Type) [Group H] (a b x : H),
      pos a b x (k+1) l = x ∧ pos a b x (k+1) r = right x (W a b (k+2)) := by
  let j : Position k := (fun _ => false,false,false)
  refine ⟨(Fin.cons false j.1,j.2),(Fin.cons true j.1,j.2),rfl,rfl,?_⟩
  intro H _ a b x
  have start (u : H) (n : ℕ) : startAt a b u n (fun _ => false) = u := by
    induction n with
    | zero => rfl
    | succ n ih => rw [startAt]; exact ih
  rw [half_pos a b x k false j, half_pos a b x k true j]
  exact ⟨start _ _, start _ _⟩

theorem orbit_all (T A : P) (S : Subgroup P) (hc : (⊤ : Subgroup P).lowerCentralSeries c = ⊥)
    (h : ∀ i < c, orbit T A i ∈ S) (j : ℕ) : orbit T A j ∈ S := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hlt : j < c
    · exact h j hlt
    let z := fun i => orbit T A (j-c+i)
    suffices z c ∈ S by simpa only [z, Nat.sub_add_cancel (le_of_not_gt hlt)] using this
    apply last_entry c z A⁻¹
    · intro i _
      rw [inv_inv]
      exact orbit_succ _ _ _
    · exact (law_iff c).mpr (fun a b => W_class a b hc) _ _
    · intro i hi
      exact ih _ (by omega)

/-- A subgroup of model elements with a lift in L that traverses the
specified word in the original group and ends in L with the right image.
J imposes the intermediate prefix conditions. -/
def movable (H : Subgroup G) (L : Subgroup H) (φ : H →* P) (g : G) (A : P)
    (J : Subgroup G) : Subgroup P where
  carrier := {u | ∃ x ∈ L, ∃ y ∈ L, φ x = u ∧ x.val ∈ J ∧ right x.val g = y.val ∧ φ y = right u A}
  one_mem' := ⟨1,L.one_mem,1,L.one_mem,map_one _,J.one_mem,by simp [right],by simp [right]⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl,hj,e,f⟩ ⟨z,hz,w,hw,rfl,hk,i,j⟩
    refine ⟨x*z,L.mul_mem hx hz,y*w,L.mul_mem hy hw,map_mul _ _ _,J.mul_mem hj hk,?_,?_⟩
    · rw [coe_mul,coe_mul,← e,← i]; unfold right; group
    · rw [map_mul,f,j]; unfold right; group
  inv_mem' := by
    rintro _ ⟨x,hx,y,hy,rfl,hj,e,f⟩
    refine ⟨x⁻¹,L.inv_mem hx,y⁻¹,L.inv_mem hy,map_inv _ _,J.inv_mem hj,?_,?_⟩
    · rw [coe_inv,coe_inv,← e]; unfold right; group
    · rw [map_inv,f]; unfold right; group


theorem orbit_shift (T A : P) (i : ℕ) :
    orbit (right T A) A i = orbit T A (i+1) := by
  unfold orbit right
  rw [pow_succ']
  group

theorem shift_all (T A : P) (S : Subgroup P) (hv : V c p P)
    (h : ∀ i < c, orbit T A (i+1) ∈ S) (j : ℕ) : orbit T A j ∈ S := by
  have h₁ := orbit_all (right T A) A S hv.2.1 (fun i hi => by rw [orbit_shift]; exact h i hi)
  have : Finite P := hv.1
  have hpos := Nat.card_pos (α := P)
  have h₂ := h₁ (Nat.card P + j - 1)
  rw [orbit_shift, Nat.sub_add_cancel (by omega)] at h₂
  simpa only [orbit,pow_add,pow_card_eq_one',one_mul] using h₂

/-- In the orbit of one marked element, the LS subgroup already
determines the action of every longer block. -/
theorem extend_lifts (F H : Subgroup G) (L : Subgroup H) (φ : H →* P)
    (a b : G) (A T : P) (hi : Set.InjOn φ L)
    (hw : ∀ i, orbit T A i ∈ movable H L φ (W a b c) A (prefixTest F a b c))
    (ha : ∀ i, orbit T A i ∈ movable H L φ a A ⊤) (j : ℕ) (hj : c ≤ j) :
    ∀ (i : ℕ) (x : H), x ∈ L → φ x = orbit T A i →
      x.val ∈ prefixTest F a b j ∧ right x.val (W a b j) = right x.val a ∧
        ∃ y ∈ L, φ y = orbit T A (i+1) ∧ right x.val a = y.val := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro i x hx e
    obtain ⟨z,hz,y,hy,ez,hj,ey,fy⟩ := hw i
    obtain ⟨u,hu,v,hv,eu,_,ev,fv⟩ := ha i
    obtain rfl : x = z := hi hx hz (e.trans ez.symm)
    obtain rfl : x = u := hi hx hu (e.trans eu.symm)
    obtain rfl : y = v := hi hy hv (fy.trans fv.symm)
    exact ⟨hj,ey.trans ev.symm,y,hy,fy.trans (orbit_succ _ _ _),ev⟩
  | succ j _ ih =>
    intro i x hx e
    obtain ⟨ht,he,y,hy,fy,ey⟩ := ih i x hx e
    obtain ⟨ht',he',_⟩ := ih _ y hy fy
    have hnew : right x.val (W a b (j+1)) = right x.val a := by
      rw [W]
      calc
        _ = right (right (right x.val (W a b j)) a) (W a b j)⁻¹ := by unfold right; group
        _ = _ := by rw [he,ey,← he']; unfold right; group
    refine ⟨(test_succ _ _ _ _ _).mpr ⟨ht,?_⟩,hnew,y,hy,fy,ey⟩
    rwa [hnew,ey]

set_option maxHeartbeats 800000 in
theorem prolong (hist : History c p G) (hc : 2 ≤ c) (F : Subgroup G) [Finite F]
    (a b t : G) (ht : t ∈ prefixTest F a b (3*c)) :
    (∀ j, c ≤ j → t ∈ prefixTest F a b j ∧ right t (W a b j) = right t a) ∧
      right t a ∈ prefixTest F a b (3*c) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hc
  let d := k+2
  let N := d+d
  have hm : ∀ i, pos a b t N i ∈ F :=
    (test_marks _ _ _ _ _).mp (test_anti F a b (show N+1 ≤ 3*d by dsimp [N,d]; omega) ht)
  let x := pos a b t N
  let H := spanMarks x
  have sub : H ≤ F := (closure_le _).mpr (Set.range_subset_iff.mpr hm)
  have : Finite H := ((Set.finite_coe_iff.mp (inferInstance : Finite F)).subset
    (show (H : Set G) ⊆ F from sub)).to_subtype
  obtain ⟨P,_,φ,A,B,T,hv,hi,model⟩ := four_positions hist a b t N
  let L : Subgroup H := closure (mark x '' {i | i.2 = (false,false)})
  have inj : Set.InjOn φ L := hi _ ⟨(false,false),rfl⟩
  have w : W A B d = A := W_class _ _ hv.2.1
  obtain ⟨l,r,hl,hr,ends'⟩ := endpoints k
  have sample (i : ℕ) (hi' : i < d) :
      orbit T A i ∈ movable H L φ (W a b d) A (prefixTest F a b d) ∧
      orbit T A (i+1) ∈ movable H L φ a A ⊤ ∧
      (i = 0 → ∃ z ∈ L, φ z = orbit T A 0 ∧ (z : H).val = t) := by
    obtain ⟨u,f,hf,hg,hp⟩ := copies a b t A B T d d i (W_persist w (Nat.le_succ d)) hi'.le
    let j (v : Bool) (q : Position (k+1)) : Position N := f (Fin.cons v q.1,q.2)
    let z (v : Bool) (q : Position (k+1)) := mark x (j v q)
    have mem (v : Bool) (q : Position (k+1)) (hq : q.2 = (false,false)) : z v q ∈ L :=
      subset_closure ⟨j v q,(hf _).trans hq,rfl⟩
    let U := orbit T A i
    have values (v : Bool) (q : Position (k+1)) :
        (z v q).val = pos a b (if v then right u (W a b (d+1)) else u) (k+1) q ∧
        φ (z v q) = pos A B (if v then right U (W A B (d+1)) else U) (k+1) q :=
      ⟨(hg _).trans (half_pos a b u (k+1) v q),
        (model _).trans ((hp _).trans (half_pos A B U (k+1) v q))⟩
    have left := values false l
    have mid := values false r
    have adj := values true r
    simp only [Bool.false_eq_true,ite_false,ite_true,(ends' _ _ _ _).1,(ends' _ _ _ _).2] at left mid adj
    have hs : right U A = orbit T A (i+1) := orbit_succ _ _ _
    have e : φ (z false r) = right U A := mid.2.trans (congrArg (right U) w)
    refine ⟨⟨z false l,mem _ _ hl,z false r,mem _ _ hr,left.2,?_,?_,e⟩,
      ⟨z false r,mem _ _ hr,z true r,mem _ _ hr,e.trans hs,mem_top _,?_,?_⟩,?_⟩
    · rw [left.1]
      apply (test_marks F a b u (k+1)).mpr
      intro q
      rw [← (show (z false q).val = pos a b u (k+1) q from (values false q).1)]
      exact sub (z false q).property
    · rw [left.1]; exact mid.1.symm
    · rw [mid.1,adj.1]; exact (joint a b u (k+1)).symm
    · rw [adj.2,← hs,joint]
      exact congrArg (fun g => right (right U g) A) w
    · intro _
      let q : Position N := (fun _ => false,false,false)
      have first (R : Type) [Group R] (a b u : R) (m : ℕ) :
          startAt a b u m (fun _ => false) = u := by
        induction m with
        | zero => rfl
        | succ m ih => rw [startAt]; exact ih
      refine ⟨mark x q,subset_closure ⟨q,rfl,rfl⟩,?_,first _ _ _ _ _⟩
      rw [model]
      simp only [orbit,pow_zero,inv_one,one_mul,mul_one]
      exact first P A B T N
  have hw := orbit_all T A _ hv.2.1 (fun i h => (sample i h).1)
  have ha := shift_all T A _ hv (fun i h => (sample i h).2.1)
  have ext := extend_lifts F H L φ a b A T inj hw ha
  obtain ⟨z,hz,ez,zt⟩ := (sample 0 (by dsimp [d]; omega)).2.2 rfl
  rw [← zt]
  constructor
  · intro j hj
    have h := ext j hj 0 z hz ez
    exact ⟨h.1,h.2.1⟩
  obtain ⟨y,hy,fy,ey⟩ := (ext d le_rfl 0 z hz ez).2.2
  rw [ey]
  exact (ext _ (by dsimp [d]; omega) _ y hy fy).1

end Saturation

/-- Proposition 4.4. Every element passing the prefix test at depth
3c passes at all greater depths. All listed actions coincide there. -/
theorem saturation (hist : History c p G) (hc : 2 ≤ c) (F : Subgroup G) [Finite F]
    (a b : G) (r : ℕ) (hr : 3*c ≤ r) :
    prefixTest F a b r = prefixTest F a b (3*c) ∧
    a ∈ normalizer (prefixTest F a b r : Set G) ∧
    ∀ j ≥ c, W a b j ∈ normalizer (prefixTest F a b r : Set G) ∧
      ∀ t ∈ prefixTest F a b r, right t (W a b j) = right t a := by
  have h := Saturation.prolong hist hc F a b
  have eq : prefixTest F a b r = prefixTest F a b (3*c) :=
    le_antisymm (test_anti F a b hr) fun t ht => ((h t ht).1 r (by omega)).1
  rw [eq]
  let J := prefixTest F a b (3*c)
  have hle : J ≤ F := (test_anti F a b (Nat.zero_le _)).trans (by rw [prefixTest]; exact inf_le_left)
  have : Finite J := ((Set.finite_coe_iff.mp (inferInstance : Finite F)).subset
    (show (J : Set G) ⊆ F from hle)).to_subtype
  have norm (u : G) (hu : ∀ t ∈ J, right t u = right t a) : u ∈ normalizer (J : Set G) := by
    apply (normalizer (J : Set G)).inv_mem_iff.mp
    apply normalizes_finite
    intro t ht
    rw [inv_inv]
    change right t u ∈ J
    rw [hu t ht]
    exact (h t ht).2
  exact ⟨rfl,norm a (fun _ _ => rfl),fun j hj =>
    let e := fun t ht => ((h t ht).1 j hj).2
    ⟨norm _ e,e⟩⟩

end Engel
