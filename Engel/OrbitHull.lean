module

public import Engel.LimitHull
public import Engel.PairCandidates

@[expose] public section

namespace Engel.Stage
open Cone Metric Subgroup
variable {Y : Stage} {D : ℝ} {S T : Set Y.X} {γ : ℝ → Y.X} {e : ℝ} {E : Subgroup Y.G}

theorem Approaches.nearby (p : Y.Approaches γ e (fun _ => S))
    {B : ℝ} (near : ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ B) :
    Y.Approaches γ e (fun _ => T) := by
  intro L
  obtain ⟨r,hr,x,hx,high⟩ := p (L+B)
  obtain ⟨y,hy,d⟩ := near x hx
  refine ⟨r,hr,y,hy,?_⟩
  have h := shift_product (γ 0) (γ 0) (γ (e*r)) x y
  rw [dist_self] at h
  linarith

theorem core_nearby {B : ℝ} (near : ∀ x ∈ S, ∃ y ∈ T, dist x y ≤ B) :
    Y.LineCore S ⊆ Y.LineCore T := by
  rintro x ⟨γ,l,a,b,h⟩
  exact ⟨γ,l,a.nearby near,b.nearby near,h⟩

theorem core_image (g : Y.G) (S : Set Y.X) :
    Y.LineCore ((g • ·) '' S) = (g • ·) '' Y.LineCore S := by
  have sub (g : Y.G) (S : Set Y.X) : (g • ·) '' Y.LineCore S ⊆ Y.LineCore ((g • ·) '' S) := by
    rintro _ ⟨_,⟨γ,l,a,b,s,rfl⟩,rfl⟩
    have step (e) (p : Y.Approaches γ e (fun _ => S)) :
        Y.Approaches (fun t => g • γ t) e (fun _ => (g • ·) '' S) := by
      intro B
      obtain ⟨r,hr,x,hx,m⟩ := p B
      exact ⟨r,hr,_,⟨x,hx,rfl⟩,(gp_iso g _ _ _).symm ▸ m⟩
    exact ⟨_,line_image l g,step _ a,step _ b,s,rfl⟩
  refine Set.Subset.antisymm ?_ (sub g S)
  have h := sub g⁻¹ ((g • ·) '' S)
  rw [Set.image_image] at h
  simp only [inv_smul_smul,Set.image_id'] at h
  exact fun x hx => ⟨g⁻¹ • x,h ⟨_,hx,rfl⟩,smul_inv_smul _ _⟩

def orbitSet (Y : Stage) (E : Subgroup Y.G) (x : Y.X) := {y | ∃ g ∈ E, g • x = y}

theorem orbit_core_base (E : Subgroup Y.G) (x y : Y.X) :
    Y.LineCore (Y.orbitSet E x) = Y.LineCore (Y.orbitSet E y) := by
  have sub (x y : Y.X) : Y.LineCore (Y.orbitSet E x) ⊆ Y.LineCore (Y.orbitSet E y) := by
    apply core_nearby (B := dist x y)
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g • y,⟨g,hg,rfl⟩,(Y.iso g _ _).le⟩
  exact Set.Subset.antisymm (sub x y) (sub y x)

def orbitHull (Y : Stage) (D : ℝ) (E : Subgroup Y.G) :=
  Y.thickHull (Y.orbitSet E Y.base) D

theorem orbit_hull_image (D : ℝ) (g : Y.G) (E : Subgroup Y.G) :
    Y.orbitHull D (E.map (MulAut.conj g).toMonoidHom) = (g • ·) '' Y.orbitHull D E := by
  have e : Y.orbitSet (E.map (MulAut.conj g).toMonoidHom) (g • Y.base) =
      (g • ·) '' Y.orbitSet E Y.base := by
    ext x
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact ⟨_,⟨a,ha,rfl⟩,by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_smul,
        inv_smul_smul]⟩
    rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,by simp only [MulEquiv.coe_toMonoidHom,MulAut.conj_apply,mul_smul,
      inv_smul_smul]⟩
  unfold orbitHull thickHull
  rw [orbit_core_base _ Y.base (g • Y.base),e,core_image]
  ext x
  let y := g⁻¹ • x
  have eq : g • y = x := smul_inv_smul g x
  have isom := Isometry.of_dist_eq (Y.iso g)
  rw [← eq]
  change infDist (g • y) _ ≤ _ ↔ _
  rw [Metric.infDist_image isom]
  exact ⟨fun h => ⟨y,h,rfl⟩,by
    rintro ⟨z,hz,he⟩
    exact (isom.injective he : z = y) ▸ hz⟩

theorem AxisLine.in_core {g : Y.G} (axis : Y.AxisLine g γ) (hg : g ∈ E) (s : ℝ) :
    γ s ∈ Y.LineCore (Y.orbitSet E Y.base) := by
  rw [orbit_core_base E Y.base (γ 0)]
  have ray (t : Y.G) (ht : t ∈ E) (e) (a : Y.SharesEnd γ t e) :
      Y.Approaches γ e (fun _ => Y.orbitSet E (γ 0)) := by
    intro B
    obtain ⟨R,N,h⟩ := a B
    exact ⟨max 0 R,le_max_left _ _,_,⟨t^N,E.pow_mem ht N,rfl⟩,h _ (le_max_right _ _) N le_rfl⟩
  exact ⟨γ,axis.1,ray _ (E.inv_mem hg) _ axis.2.2,ray _ hg _ axis.2.1,s,rfl⟩

theorem AxisLine.in_hull {g : Y.G} (axis : Y.AxisLine g γ) (hg : g ∈ E) (hd : 0 ≤ D) (s : ℝ) :
    γ s ∈ Y.orbitHull D E := by
  change infDist (γ s) _ ≤ 10000*D
  rw [infDist_zero_of_mem (axis.in_core hg s)]
  linarith

theorem orbit_strong [ProperSpace Y.X] [ProperlyDiscontinuousSMul Y.G Y.X]
    (cover : Y.CompactCover) (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (hd : 0 < D)
    {g : Y.G} (hg : g ∈ E) (inf : ¬ IsOfFinOrder g) :
    Strong D (Y.orbitHull D E) := by
  obtain ⟨γ,axis⟩ := axis_exists cover seg hyp hd inf
  exact thick_strong seg hyp hd.le ⟨γ 0,axis.in_core hg 0⟩

end Engel.Stage
