module

public import Engel.PeriodTracks

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {g h : Words} {a c k : ℤ} {x y z p q : Point}

theorem track_translate (w : Words) (h : p ∈ track i b g) : w • p ∈ track i b (w*g) := by
  obtain ⟨a,c,h,l⟩ := h
  refine ⟨a,c,h,?_⟩
  simpa only [site,vertex_mul,mul_assoc] using arc_move w l

theorem track_image (w g : Words) (i : Bool) (b : ℕ) :
    (w • ·) '' track i b g = track i b (w*g) := by
  ext p
  constructor
  · rintro ⟨x,h,rfl⟩; exact track_translate w h
  intro h
  exact ⟨w⁻¹ • p,by simpa only [inv_mul_cancel_left] using track_translate w⁻¹ h,smul_inv_smul _ _⟩

theorem track_advance (z : ℤ) : track i b (g * initial i b ^ z) = track i b g := by
  have s (k : ℤ) : site i b (g * initial i b ^ z) k = site i b g (z+k) := by
    rw [site,site,mul_assoc,zpow_add]
  ext p
  constructor
  · rintro ⟨a,c,t,h⟩
    rw [s,s] at h
    exact ⟨_,_,add_le_add_right t z,h⟩
  rintro ⟨a,c,t,h⟩
  exact ⟨a-z,c-z,by omega,by rw [s,s,add_sub_cancel,add_sub_cancel]; exact h⟩

theorem track_endpoints (l : x ∈ track i b g) (r : y ∈ track i b g) :
    ∃ (a : ℤ) (n : ℕ), x ∈ arc (site i b g a) (vertex (g * initial i b ^ a * initial i b ^ n)) ∧
      y ∈ arc (site i b g a) (vertex (g * initial i b ^ a * initial i b ^ n)) := by
  obtain ⟨a,c,le,u,v⟩ := track_pair l r
  let n := (c-a).toNat
  have e : site i b g c = vertex (g * initial i b ^ a * initial i b ^ n) := by
    rw [site,show c = a+(n:ℤ) by unfold n; omega,zpow_add,zpow_natCast,mul_assoc]
  exact ⟨a,n,e ▸ u,e ▸ v⟩

theorem track_read {u v : Words} (l : vertex u ∈ track i b g) (r : vertex v ∈ track i b g) :
    (∃ (a : ℤ) (_n : ℕ) (p q : Tape), copies i b _n = p ++ (u⁻¹*v).toWord ++ q ∧
      g * initial i b ^ a * mk p = u) ∨
    (∃ (a : ℤ) (_n : ℕ) (p q : Tape), copies i b _n = p ++ (v⁻¹*u).toWord ++ q ∧
      g * initial i b ^ a * mk p = v) := by
  obtain ⟨a,n,x,y⟩ := track_endpoints l r
  rcases le_total (dist (site i b g a) (vertex u)) (dist (site i b g a) (vertex v)) with e|e
  · left
    have f := path_label (initial i b) x y e
    rw [copies_value] at f
    exact ⟨a,n,_,_,f,by rw [mk_toWord,mul_inv_cancel_left]⟩
  right
  have f := path_label (initial i b) y x e
  rw [copies_value] at f
  exact ⟨a,n,_,_,f,by rw [mk_toWord,mul_inv_cancel_left]⟩

theorem track_recognition {u v : Words} (pos : 0 < b)
    (l : vertex u ∈ track i b g) (r : vertex v ∈ track i b g)
    (l' : vertex u ∈ track j b h) (r' : vertex v ∈ track j b h)
    (long : 2*(16*b+1) < steps u v) :
    i = j ∧ ∃ z : ℤ, h = g * initial i b ^ z := by
  have back := long
  rw [steps_symm] at back
  have rev (x y : Words) : (x⁻¹*y).toWord = invRev (y⁻¹*x).toWord := by
    rw [← toWord_inv,mul_inv_rev,inv_inv]
  rcases track_read l r with ⟨a,n,p,q,e,f⟩|⟨a,n,p,q,e,f⟩ <;>
    rcases track_read l' r' with ⟨c,m,u',v',t,w⟩|⟨c,m,u',v',t,w⟩
  · obtain ⟨rfl,z,k⟩ := common_label pos e t long (f.trans w.symm)
    refine ⟨rfl,a+z-c,?_⟩
    rw [zpow_sub,zpow_add,← mul_assoc,← mul_assoc,← k,mul_inv_cancel_right]
  · rw [rev] at t
    exact (opposed_label pos e t long).elim
  · rw [rev] at t
    exact (opposed_label pos e t back).elim
  obtain ⟨rfl,z,k⟩ := common_label pos e t back (f.trans w.symm)
  refine ⟨rfl,a+z-c,?_⟩
  rw [zpow_sub,zpow_add,← mul_assoc,← mul_assoc,← k,mul_inv_cancel_right]

end Engel.Cayley
