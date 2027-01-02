module

public import Engel.ConeMetric

@[expose] public section

namespace Engel.Cone
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
    {D ρ : ℝ} {F : Set (Set X)} (h : ∀ C ∈ F, Strong D C)
    (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F)
    (iso : ∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y)

theorem carrier_mem (Y : pieces D F h) : Y.val.carrier ∈ F := by
  obtain ⟨_,⟨C,rfl⟩⟩ := Y
  exact C.property

theorem piece_ext {Y Z : pieces D F h} (e : Y.val.carrier = Z.val.carrier) : Y = Z := by
  obtain ⟨_,⟨C,rfl⟩⟩ := Y
  obtain ⟨_,⟨B,rfl⟩⟩ := Z
  have eq : C = B := Subtype.ext e
  subst B
  rfl

noncomputable def translate (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F) (g : G)
    (Y : pieces D F h) : pieces D F h :=
  let C : F := ⟨_,inv g _ (carrier_mem h Y)⟩
  ⟨strongPiece C.val (h _ C.property),C,rfl⟩

theorem translate_one (Y : pieces D F h) : translate h inv 1 Y = Y := by
  apply piece_ext
  change ((1 : G) • ·) '' Y.val.carrier = _
  simp

theorem translate_mul (a b : G) (Y : pieces D F h) :
    translate h inv (a*b) Y = translate h inv a (translate h inv b Y) := by
  apply piece_ext
  change ((a*b) • ·) '' Y.val.carrier = (a • ·) '' ((b • ·) '' Y.val.carrier)
  simp [Set.image_image,mul_smul]

theorem in_translate (g : G) {Y : pieces D F h} {x : X} (hx : x ∈ Y.val.carrier) :
    g • x ∈ (translate h inv g Y).val.carrier := ⟨x,hx,rfl⟩

include iso in
theorem Travel.smul {C : Set X} {x y : X} {a : ℝ} (t : Travel C x y a) (g : G) :
    Travel ((g • ·) '' C) (g • x) (g • y) a := by
  obtain ⟨ha,f,rfl,rfl,hf,speed⟩ := t
  exact ⟨ha,fun u => g • f u,rfl,rfl,fun u hu hv => ⟨_,hf u hu hv,rfl⟩,
    fun u v hu huv hv => (iso _ _ _).trans_le (speed u v hu huv hv)⟩

include iso in
theorem translate_le (g : G) (Y : pieces D F h) {x y : X}
    (hx : x ∈ Y.val.carrier) (hy : y ∈ Y.val.carrier) :
    (translate h inv g Y).val.length (g • x) (g • y) ≤ Y.val.length x y := by
  obtain ⟨_,⟨C,rfl⟩⟩ := Y
  exact (h _ C.property).le hx hy (fun _ t => (t.smul iso g).upper)

include iso in
theorem translate_length (g : G) (Y : pieces D F h) {x y : X}
    (hx : x ∈ Y.val.carrier) (hy : y ∈ Y.val.carrier) :
    (translate h inv g Y).val.length (g • x) (g • y) = Y.val.length x y := by
  refine le_antisymm (translate_le h inv iso g Y hx hy) ?_
  have k := translate_le h inv iso g⁻¹ _ (in_translate h inv g hx) (in_translate h inv g hy)
  rwa [← translate_mul,inv_mul_cancel,translate_one,inv_smul_smul,inv_smul_smul] at k

noncomputable def rotate (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F) (g : G) :
    Point (pieces D F h) ρ → Point (pieces D F h) ρ
  | .base x => .base (g • x)
  | .apex Y => .apex (translate h inv g Y)
  | .inner _ _ hx r hr ht => .inner _ _ (in_translate h inv g hx) r hr ht

@[instance_reducible]
noncomputable def coneAction (inv : ∀ g : G, ∀ C ∈ F, (g • ·) '' C ∈ F) (ρ : ℝ) :
    MulAction G (Point (pieces D F h) ρ) where
  smul := rotate h inv
  one_smul p := by
    change rotate h inv 1 p = p
    cases p <;> simp only [rotate,translate_one,one_smul]
  mul_smul a b p := by
    change rotate h inv (a*b) p = rotate h inv a (rotate h inv b p)
    cases p <;> simp only [rotate,translate_mul,mul_smul]

theorem Coord.rotate {Y : pieces D F h} {x : X} {r : ℝ} {p : Point (pieces D F h) ρ}
    (i : Coord Y x r p) (g : G) :
    Coord (translate h inv g Y) (g • x) r (Cone.rotate h inv g p) := by
  cases i with
  | rim hx => exact .rim (in_translate h inv g hx)
  | tip hx => exact .tip (in_translate h inv g hx)
  | inside hx _ a b => exact .inside (in_translate h inv g hx) _ a b

include iso in
theorem Walk.rotate (hr : 1 ≤ ρ) {p q : Point (pieces D F h) ρ} {a : ℝ}
    (w : Walk p q a) (g : G) : Walk (Cone.rotate h inv g p) (Cone.rotate h inv g q) a := by
  induction w with
  | start => exact .start
  | flat _ y ih => exact (iso g _ y) ▸ (ih.flat (g • y))
  | @arc p q a _ Y x y r t i j ih =>
    have k := ih.arc (i.rotate h inv g) (j.rotate h inv g)
    rwa [stepCost,translate_length h inv iso g Y (i.bounds hr).1 (j.bounds hr).1] at k

include iso in
theorem rotate_iso (hr : 1 ≤ ρ) (g : G) (p q : Point (pieces D F h) ρ) :
    glued (rotate h inv g p) (rotate h inv g q) = glued p q := by
  have le (g : G) (p q : Point (pieces D F h) ρ) :
      glued (rotate h inv g p) (rotate h inv g q) ≤ glued p q :=
    le_csInf (connected hr (pieces_laws h) (pieces_nonempty h) p q) fun _ w =>
      (Walk.rotate h inv iso hr w g).upper hr
  let := coneAction h inv ρ
  have e (x : Point (pieces D F h) ρ) : rotate h inv g⁻¹ (rotate h inv g x) = x :=
    inv_smul_smul g x
  exact le_antisymm (le _ _ _) (by simpa only [e] using le g⁻¹ (rotate h inv g p) (rotate h inv g q))

end Engel.Cone
