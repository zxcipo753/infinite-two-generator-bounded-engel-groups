module

public import Engel.DevelopedEdge

@[expose] public section

namespace Engel.Stage
variable {Y : Stage} {D ρ ℓ M : ℝ} {x y q s l r : Y.X} {T : Set Y.X} {a b g : Y.G}

/-- All marked points on all constituent edges, in the group action. -/
def marksOn (Y : Stage) (a b : Y.G) (l r : Y.X) (n : ℕ) : Set Y.X :=
  {v | ∃ u ∈ labels a b n, ∃ z ∈ ({l,r} : Set Y.X), u • z = v}

theorem marks_zero : Y.marksOn a b l r 0 =
    {l,r} ∪ (b • ·) '' ({l,r} : Set Y.X) := by
  ext v
  simp [marksOn,labels,Set.mem_insert_iff]
  grind

theorem marks_step (n : ℕ) : Y.marksOn a b l r (n+1) =
    Y.marksOn a b l r n ∪ (W a b (n+1) • ·) '' Y.marksOn a b l r n := by
  simp only [marksOn,labels]
  ext v
  constructor
  · rintro ⟨u,hu,z,hz,rfl⟩
    rcases hu with h|⟨w,hw,rfl⟩
    · exact Or.inl ⟨_,h,z,hz,rfl⟩
    exact Or.inr ⟨_,⟨w,hw,z,hz,rfl⟩,(mul_smul _ _ _).symm⟩
  rintro (⟨u,hu,z,hz,rfl⟩|⟨_,⟨u,hu,z,hz,rfl⟩,rfl⟩)
  · exact ⟨u,Or.inl hu,z,hz,rfl⟩
  exact ⟨_,Or.inr ⟨u,hu,rfl⟩,z,hz,mul_smul _ _ _⟩

theorem reflected_panel (unit : Panel D ρ ℓ x y y x {l,r})
    (ha : Y.Swing ρ ℓ x y a) (hb : Y.Swing ρ ℓ y x b) (n : ℕ) :
    Panel D ρ ℓ x y (W a b n • x) (W a b n • y) (Y.marksOn a b l r n) ∧
    (2:ℝ)^(n+1)*(ℓ-18*ρ)+18*ρ ≤ dist x (W a b n • x) ∧
    dist x (W a b n • x) ≤ (2:ℝ)^(n+1)*(ℓ+4*ρ)-4*ρ := by
  induction n with
  | zero =>
    rw [marks_zero,show W a b 0 = b from rfl]
    have h := unit.length hb
    refine ⟨unit.fold hb,?_,?_⟩ <;> norm_num <;> linarith [unit.first,h.1,h.2]
  | succ n ih =>
    have h : Y.Swing ρ ℓ (W a b n • x) (W a b n • y) (W a b (n+1)) := ha.conj _
    rw [marks_step,pow_succ _ (n+1)]
    have e := ih.1.length h
    exact ⟨ih.1.fold h,by linarith [e.1,ih.2.1],by linarith [e.2,ih.2.2]⟩

theorem project_to_chord (seg : Y.Segments) (hyp : Hyperbolic Y.X D) (u v z : Y.X) :
    ∃ w, dist u w + dist w v = dist u v ∧ dist w z ≤ gp u v z + 2*D := by
  let S := {w | dist u w + dist w v = dist u v}
  have hs : Chord u v S := by
    intro t ht le
    obtain ⟨w,_,h,k⟩ := seg u v t ht le
    exact ⟨w,show dist u w + dist w v = _ by linarith,h,k⟩
  obtain ⟨w,hw,e⟩ := chord_point hyp hs z
  exact ⟨w,hw,(dist_comm _ _).trans_le e⟩

theorem Panel.junction (p : Panel D ρ ℓ x y q s T)
    (seg : Y.Segments) (h : Y.Swing ρ ℓ q s g) (big : 30*ρ ≤ M)
    (z : Y.X) (hz : z ∈ ({q,g • q} : Set Y.X)) :
    ∃ t, dist x t + dist t (g • x) = dist x (g • x) ∧ dist t z ≤ M/2 := by
  obtain ⟨t,ht,d⟩ := project_to_chord seg p.hyp x (g • x) q
  have w := (p.turn h).2
  have e := h.1
  unfold disp at e
  refine ⟨t,ht,?_⟩
  rcases Set.mem_insert_iff.mp hz with rfl|eq
  · linarith [p.delta,p.scale]
  rw [Set.mem_singleton_iff.mp eq]
  linarith [p.delta,p.scale,dist_triangle t q (g • q)]

theorem Panel.trisections (p : Panel D ρ ℓ x y q s T)
    (seg : Y.Segments) (big : 30*ρ ≤ M) (short : 100*M ≤ ℓ)
    (z : Y.X) (hz : z ∈ T) :
    ∃ t, Middle D M 0 x q t ∧ dist t z ≤ 20*D := by
  obtain ⟨t,ht,d⟩ := project_to_chord seg p.hyp x q z
  obtain ⟨a,b,c⟩ := p.inside z hz
  refine ⟨t,⟨?_,?_,?_⟩,by linarith [p.delta]⟩
  · unfold gp; linarith [dist_comm t x]
  · rw [Nat.cast_zero]; linarith [p.delta,p.scale,dist_triangle x t z]
  · rw [Nat.cast_zero]; linarith [p.delta,p.scale,dist_triangle q t z]

end Engel.Stage
