module

public import Engel.OrbitNet
public import Engel.ApexConsequences

@[expose] public section

namespace Engel
open Bounds Stage Subgroup NC

def RichImage (M : Type) [Group M] : Prop :=
  ∃ (G : Type) (_ : Group G) (φ : M →* G), Function.Surjective φ ∧ Rich G

theorem RichImage.preimage {M G : Type} [Group M] [Group G] (r : RichImage G)
    (q : M →* G) (onto : Function.Surjective q) : RichImage M := by
  obtain ⟨H,gr,f,s,h⟩ := r
  exact ⟨H,gr,f.comp q,s.comp onto,h⟩

namespace PositiveStage
variable {r : Size} (cls : r.c = c F) (hp : P F < r.p)

theorem infinite {u b : ℕ} (T : PositiveStage u b r) : Infinite T.Y.G :=
  ⟨fun _ => T.non_elementary inferInstance⟩

include cls hp

theorem rich_after (T : PositiveStage F (blocks F) r) {Z : Stage}
    (D : RegularStep T.Y Z F scales r) (net : Z.Net (4*10^35)) (v : D.cone.nodes) :
    Rich Z.G := by
  have := D.geom.proper
  have := D.geom.discrete
  have compat := fun w => D.cone.from_stabilizer (D.models w)
  obtain ⟨g,_,pow,fresh⟩ := (D.cone.node_conclusions (by linarith [finite_scale F])
    compat D.lengths T.retained.history T.geom.segments T.geom.hyperbolic
    D.geom.segments D.geom.hyperbolic v).1
  obtain ⟨w,fix,_,bound⟩ := D.cone.fresh_square (finite_scale F) D.chords D.axes
    T.geom.segments T.geom.hyperbolic T.retained.width D.geom.segments D.geom.hyperbolic
    (fun z => D.cone.model_of_compatible z (compat z)) D.lengths pow fresh
  let U := T.advance cls D
  have fin : IsOfFinOrder (g^2) := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    exact ⟨r.p,r.prime.pos,by rw [← pow_mul,mul_comm,pow_mul,pow,one_pow]⟩
  have stat : g^2 • w.val = w.val := by rw [pow_two,mul_smul,fix,fix]
  obtain ⟨b,hb,lo,hi⟩ := paired (u := F) D.geom U.infinite net fin stat bound
  exact U.rich_pair cls hp fin hb lo hi

theorem rich_near (T : PositiveStage F (blocks F) r) (net : T.Y.Net (4*10^35)) :
    RichImage T.Y.G := by
  obtain ⟨g,inf⟩ : ∃ g : T.Y.G, ¬ IsOfFinOrder g := by
    have := T.geom.proper
    have := T.geom.discrete
    have := T.infinite
    exact infinite_order T.geom.cover T.geom.segments T.geom.hyperbolic (by norm_num)
  obtain ⟨n,h⟩ := exists_nat_gt (T.Y.disp g T.Y.base)
  induction n generalizing T with
  | zero => exact False.elim ((not_lt_of_ge (show (0:ℝ) ≤ T.Y.disp g T.Y.base from dist_nonneg))
      (by simpa using h))
  | succ n ih =>
    obtain ⟨Z,⟨D⟩⟩ := successor r cls hp T
    have net' : Z.Net (4*10^35) := by
      intro z
      obtain ⟨a,ha⟩ := net.next D.cone D.base z
      exact ⟨a,by linarith⟩
    by_cases ex : Nonempty D.cone.nodes
    · exact ⟨Z.G,Z.grp,D.f,D.cone.epi,rich_after cls hp T D net' ex.some⟩
    have inj := D.empty (not_nonempty_iff.mp ex)
    have stays : ¬ IsOfFinOrder (D.f g) := by
      intro tors
      obtain ⟨m,pos,p⟩ := isOfFinOrder_iff_pow_eq_one.mp tors
      exact inf (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,pos,inj (by rw [map_pow,p,map_one])⟩)
    have large : 10^31 < T.Y.disp g T.Y.base := by
      obtain ⟨t,_,st⟩ := stable_exists (Y := T.Y) g
      exact lt_of_not_ge fun e => stays (D.kill g inf t st ((stable_le st _).trans e))
    have lt : Z.disp (D.f g) Z.base < n := by
      have e := D.cone.contracted (by linarith [finite_scale F]) D.base g
      rw [Nat.cast_succ] at h
      linarith
    exact (ih (T.advance cls D) net' (D.f g) stays lt).preimage _ D.cone.epi

theorem rich (T : PositiveStage F (blocks F) r) : RichImage T.Y.G := by
  obtain ⟨R,net⟩ := net_exists T.geom
  obtain ⟨n,h⟩ := exists_nat_gt R
  induction n generalizing T R with
  | zero =>
    rw [Nat.cast_zero] at h
    apply rich_near cls hp T
    intro x
    obtain ⟨a,ha⟩ := net x
    exact ⟨a,by linarith⟩
  | succ n ih =>
    by_cases le : R ≤ 4*10^35
    · apply rich_near cls hp T
      intro x
      obtain ⟨a,ha⟩ := net x
      exact ⟨a,ha.trans le⟩
    obtain ⟨Z,⟨D⟩⟩ := successor r cls hp T
    rw [Nat.cast_succ] at h
    exact (ih (T.advance cls D) _ (net.next D.cone D.base) (by linarith)).preimage _ D.cone.epi

end PositiveStage
end Engel
