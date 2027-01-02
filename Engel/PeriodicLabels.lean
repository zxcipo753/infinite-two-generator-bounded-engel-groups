module

public import Engel.RunSpacing

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {p q r t s : Tape} {g h : Words}

theorem reverse_run (i a : Bool) (n : ℕ) :
    invRev (tagRun i a n) = tagRun i (!a) n := by
  simp [tagRun,stripe,invRev,List.reverse_replicate,List.map_replicate]

theorem common_label (pos : 0 < b)
    (l : copies i b m = p ++ s ++ q) (r' : copies j b n = r ++ s ++ t)
    (long : 2*(16*b+1) < s.length) (link : g * mk p = h * mk r) :
    i = j ∧ ∃ z : ℤ, h = g * initial i b ^ z := by
  obtain ⟨d,a,c,e⟩ := find_run pos l long
  rw [e] at l r'
  have loc : copies i b m = (p++a) ++ (tagRun i false d ++ (c++q)) := by
    simp only [l,List.append_assoc]
  have loc' : copies j b n = (r++a) ++ (tagRun i false d ++ (c++t)) := by
    simp only [r',List.append_assoc]
  obtain ⟨_,_,z,f⟩ := run_location pos loc
  obtain ⟨rfl,_,w,k⟩ := run_location pos loc'
  have u := congrArg (· * mk a) link
  rw [mul_assoc,mul_assoc,mul_mk,mul_mk,f,k,← mul_assoc,← mul_assoc] at u
  have y := mul_right_cancel u
  refine ⟨rfl,(z:ℤ)-w,?_⟩
  rw [zpow_sub,zpow_natCast,zpow_natCast,← mul_assoc,y,mul_inv_cancel_right]

theorem opposed_label (pos : 0 < b)
    (l : copies i b m = p ++ s ++ q) (r' : copies j b n = r ++ invRev s ++ t)
    (long : 2*(16*b+1) < s.length) : False := by
  obtain ⟨d,a,c,e⟩ := find_run pos l long
  rw [e,invRev_append,invRev_append,reverse_run] at r'
  have h : copies j b n = (r++invRev c) ++ (tagRun i true d ++ (invRev a++t)) := by
    simp only [r',Bool.not_false,List.append_assoc]
  exact (by decide : true ≠ false) (run_location pos h).2.1

theorem cut_label {x y z : Words} (h : vertex y ∈ arc (vertex x) (vertex z)) :
    (x⁻¹*z).toWord = (x⁻¹*y).toWord ++ (y⁻¹*z).toWord := by
  change dist (vertex x) (vertex y) + dist (vertex y) (vertex z) = _ at h
  rw [vertex_dist,vertex_dist,vertex_dist,span,span,span,← add_mul] at h
  have k : steps x y + steps y z = steps x z := by
    exact_mod_cast mul_right_cancel₀ unit_pos.ne' h
  have r := toWord_mul_sublist (x⁻¹*y) (y⁻¹*z)
  rw [mul_assoc,mul_inv_cancel_left] at r
  exact r.eq_of_length (by rw [List.length_append]; exact k.symm)

theorem path_label {u v : Words} (w : Words)
    (a : vertex u ∈ arc (vertex g) (vertex (g*w^n)))
    (b : vertex v ∈ arc (vertex g) (vertex (g*w^n)))
    (le : dist (vertex g) (vertex u) ≤ dist (vertex g) (vertex v)) :
    (w^n).toWord = (g⁻¹*u).toWord ++ (u⁻¹*v).toWord ++ (v⁻¹*(g*w^n)).toWord := by
  have t : vertex u ∈ arc (vertex g) (vertex v) := by
    change dist _ _ + dist _ _ = _
    rw [between _ _ _ _ a b le]; ring
  have h := cut_label b
  rw [inv_mul_cancel_left,cut_label t] at h
  exact h

end Engel.Cayley
