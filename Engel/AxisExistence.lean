module

public import Engel.AxisConstruction

@[expose] public section

namespace Engel.Stage
open Cone
variable {Y : Stage} {D t : ℝ} {g : Y.G} {γ : ℝ → Y.X}

theorem powers_escape (stable : Y.Stable g t) (ht : 0 < t) (x : Y.X) (R : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, R ≤ Y.disp (g^n) x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R/t)
  exact ⟨N,fun n hn => ((div_lt_iff₀ ht).mp (hN.trans_le (Nat.cast_le.mpr hn))).le.trans
    (stable_le (stable.pow n) x)⟩

theorem shift_product (x y z w o : Y.X) :
    gp z w x - dist x y - dist w o ≤ gp z o y := by
  unfold gp
  linarith [dist_triangle x y z,dist_triangle x y w,dist_triangle y o w,
    dist_triangle z w o,dist_comm o w]

theorem orbit_end {k : ℕ} (hk : 0 < k) (stable : Y.Stable (g^k) t)
    (ht : 0 < t) (x : Y.X) {e C : ℝ}
    (align : ∀ s ≥ 0, ∀ m : ℕ, min s (Y.disp ((g^k)^m) x) - C ≤
      gp (γ (e*s)) ((g^k)^m • x) x) :
    Y.SharesEnd γ g e := by
  obtain ⟨i,_,hi⟩ := (Finset.range k).exists_max_image (fun r => Y.disp (g^r) (γ 0))
    ⟨0,Finset.mem_range.mpr hk⟩
  intro B
  let R := B + C + 2*dist x (γ 0) + Y.disp (g^i) (γ 0)
  obtain ⟨N,hN⟩ := powers_escape stable ht x R
  refine ⟨max 0 R,N*k,fun s hs n hn => ?_⟩
  let m := n/k
  have hm : R ≤ Y.disp ((g^k)^m) x := hN m ((Nat.le_div_iff_mul_le hk).mpr hn)
  have lo : R ≤ min s (Y.disp ((g^k)^m) x) := le_min ((le_max_right _ _).trans hs) hm
  have e' : g^n = (g^k)^m * g^(n%k) := by
    rw [← pow_mul,← pow_add,Nat.div_add_mod]
  have gap : dist ((g^k)^m • x) (g^n • γ 0) ≤ dist x (γ 0) + Y.disp (g^i) (γ 0) := by
    rw [e',mul_smul,Y.iso]
    exact (dist_triangle _ (γ 0) _).trans (add_le_add le_rfl
      (hi _ (Finset.mem_range.mpr (Nat.mod_lt n hk))))
  have p := align s ((le_max_left _ _).trans hs) m
  apply le_trans _ (shift_product x _ _ ((g^k)^m • x) _)
  unfold R at lo
  linarith

/-- An oriented line for every infinite-order element. A sufficiently
straight power supplies the two sequences of endpoints. The limiting
line is parametrized by all real numbers. -/
theorem axis_exists [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    (inf : ¬ IsOfFinOrder g) : ∃ γ, Y.AxisLine g γ := by
  let x := Y.base
  obtain ⟨k,q,hk,a⟩ := straight_power cover seg hyp hd inf x
  obtain ⟨t,ht,stable⟩ := positive_length cover seg hyp hd inf
  have pos : 0 < k*t := mul_pos (Nat.cast_pos.mpr hk) ht
  have far (R : ℝ) : ∃ n : ℕ, R ≤ Y.disp ((g^k)^n) x := by
    obtain ⟨n,hn⟩ := powers_escape (stable.pow k) pos x R
    exact ⟨n,hn n le_rfl⟩
  choose z bound metric h₁ h₂ using a.chord_family seg far
  obtain ⟨γ,l,lim⟩ := finite_limit z (x := x) (fun s => ⟨_,fun S => bound S s⟩) metric
  refine ⟨γ,l,?_,?_⟩
  · apply orbit_end hk (stable.pow k) pos x (C := q+2*D+D)
    intro s hs m
    rw [← sub_sub]
    exact limit_direction (d := fun n => Y.disp ((g^k)^n) x) (P := fun n => (g^k)^n • x)
      lim h₁ s hs m
  apply orbit_end hk (stable.inv.pow k) pos x (C := q+2*D+D)
  intro s hs m
  rw [← sub_sub,inv_pow g k]
  exact limit_direction (d := fun n => Y.disp ((g^k)⁻¹^n) x) (P := fun n => (g^k)⁻¹^n • x)
    lim h₂ s hs m

theorem AxisLine.pow (a : Y.AxisLine g γ) {k : ℕ} (hk : 0 < k) :
    Y.AxisLine (g^k) γ := by
  have aux (h : Y.G) (e : ℝ) (p : Y.SharesEnd γ h e) : Y.SharesEnd γ (h^k) e := by
    intro B
    obtain ⟨R,N,r⟩ := p B
    refine ⟨R,N,fun s hs m hm => ?_⟩
    rw [← pow_mul]
    exact r s hs _ (hm.trans (Nat.le_mul_of_pos_left _ hk))
  exact ⟨a.1,aux _ _ a.2.1,by rw [← inv_pow]; exact aux _ _ a.2.2⟩

end Engel.Stage
