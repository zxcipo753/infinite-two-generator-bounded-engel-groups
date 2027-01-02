module

public import Engel.TrackLabels

@[expose] public section

namespace Engel.Cayley
open FreeGroup

variable {i j : Bool} {b m n : ℕ} {p q r t s : Tape} {g h : Words}

/-- A marked run ends within the first 12b−1 letters of a block. A suffix
starting in that run has at most 8b+1 letters left in the block. -/
def MarkedRuns (i : Bool) (b : ℕ) (s : Tape) :=
  (s = [] ∨ Tagged i (12*b-1) s) ∧
  ∀ p r, s = p ++ r → r.length < 20*b ∨ Tagged i (20*b) r

theorem MarkedRuns.prepend (ht : MarkedRuns i b t) (j : ℕ) (a c : Tape)
    (pre : (a ++ tagRun i false j).length ≤ 12*b-1)
    (post : (tagRun i false j ++ c).length ≤ 8*b+1) (pos : 0 < b) :
    MarkedRuns i b ((a ++ tagRun i false j ++ c) ++ t) := by
  refine ⟨Or.inr ⟨j,a,c++t,by rw [List.append_assoc _ c],pre⟩,?_⟩
  intro p r e
  rcases List.append_eq_append_iff.mp e with ⟨v,_,f⟩|⟨v,f,rfl⟩
  · exact ht.2 v r f
  rw [List.append_assoc] at f
  rcases List.append_eq_append_iff.mp f with ⟨w,_,d⟩|⟨w,d,rfl⟩
  · rw [d,List.length_append] at post
    rcases ht.1 with eq|⟨u,l,r,e',len⟩
    · left; rw [eq,List.append_nil]; omega
    right
    refine ⟨u,v++l,r,by simp only [e',List.append_assoc],?_⟩
    rw [List.append_assoc,List.length_append]
    omega
  right
  refine ⟨j,w,c++t,by simp only [List.append_assoc],?_⟩
  rw [d,List.append_assoc,List.length_append] at pre
  omega

theorem MarkedRuns.period (ht : MarkedRuns i b t) (n : ℕ) (l : 0 < n) (r : n ≤ b) :
    MarkedRuns i b (tape i n ++ t) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    have eq : chunk i n = first i n ++ tagRun i false n ++ List.replicate (4*n+4) (!i,true) := by
      simp only [chunk,tagRun,stripe,List.append_assoc,List.singleton_append]
    rw [tape,eq]
    have pre : (first i n ++ tagRun i false n).length + 1 ≤ 12*b := by
      simp [first,stripe,tagRun]; omega
    have post : (tagRun i false n ++ List.replicate (4*n+4) (!i,true)).length ≤ 8*b+1 := by
      simp [tagRun,stripe]; omega
    by_cases p : n = 0
    · rw [← List.append_assoc (tape i n),← List.append_assoc (tape i n)]
      apply ht.prepend
      · rw [List.append_assoc,List.length_append,tape_length]; subst n; simp [first,tagRun,stripe]; omega
      · omega
      omega
    rw [List.append_assoc (tape i n)]
    apply ih _ (by omega) (by omega)
    exact ht.prepend _ _ _ (by omega) (by omega) (by omega)

theorem marked_runs (i : Bool) (pos : 0 < b) (n : ℕ) : MarkedRuns i b (copies i b n) := by
  induction n with
  | zero =>
    refine ⟨Or.inl rfl,fun p r e => Or.inl ?_⟩
    change [] = p++r at e
    simp at e
    simpa [e.2] using (show 0 < 20*b by omega)
  | succ n ih =>
    rw [copies,List.replicate_succ,List.flatten_cons]
    exact ih.period b pos le_rfl

theorem marked_run_in_path (pos : 0 < b) {n : ℕ} {p s q : Tape} (eq : copies i b n = p ++ s ++ q)
    (long : 20*b ≤ s.length) :
    ∃ j : ℕ, ∃ a c : Tape, s = a ++ tagRun i false j ++ c := by
  rw [List.append_assoc] at eq
  rcases (marked_runs i pos n).2 _ _ eq with h|⟨j,a,c,e,d⟩
  · rw [List.length_append] at h; omega
  rcases List.append_eq_append_iff.mp e with ⟨w,f,_⟩|⟨w,f,_⟩
  · have len := d
    rw [f,List.length_append] at len
    have nil : w = [] := List.length_eq_zero_iff.mp (by omega)
    rw [nil,List.append_nil] at f
    exact ⟨j,a,[],by rw [List.append_nil,f]⟩
  exact ⟨j,a,w,f⟩

theorem common_run_shift (pos : 0 < b)
    (l : copies i b m = p ++ s ++ q) (r' : copies j b n = r ++ s ++ t)
    (long : 20*b ≤ s.length) (link : g * mk p = h * mk r) :
    i = j ∧ ∃ z : ℤ, h = g * initial i b ^ z := by
  obtain ⟨d,a,c,e⟩ := marked_run_in_path pos l long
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

theorem opposed_run_excluded (pos : 0 < b)
    (l : copies i b m = p ++ s ++ q) (r' : copies j b n = r ++ invRev s ++ t)
    (long : 20*b ≤ s.length) : False := by
  obtain ⟨d,a,c,e⟩ := marked_run_in_path pos l long
  rw [e,invRev_append,invRev_append,reverse_run] at r'
  have h : copies j b n = (r++invRev c) ++ (tagRun i true d ++ (invRev a++t)) := by
    simp only [r',Bool.not_false,List.append_assoc]
  exact (by decide : true ≠ false) (run_location pos h).2.1

theorem twenty_recognition {u v : Words} (pos : 0 < b)
    (l : vertex u ∈ track i b g) (r : vertex v ∈ track i b g)
    (l' : vertex u ∈ track j b h) (r' : vertex v ∈ track j b h)
    (long : 20*b ≤ steps u v) :
    i = j ∧ ∃ z : ℤ, h = g * initial i b ^ z := by
  have back := long
  rw [steps_symm] at back
  have rev (x y : Words) : (x⁻¹*y).toWord = invRev (y⁻¹*x).toWord := by
    rw [← toWord_inv,mul_inv_rev,inv_inv]
  rcases track_read l r with ⟨a,n,p,q,e,f⟩|⟨a,n,p,q,e,f⟩ <;>
    rcases track_read l' r' with ⟨c,m,u',v',t,w⟩|⟨c,m,u',v',t,w⟩
  · obtain ⟨rfl,z,k⟩ := common_run_shift pos e t long (f.trans w.symm)
    refine ⟨rfl,a+z-c,?_⟩
    rw [zpow_sub,zpow_add,← mul_assoc,← mul_assoc,← k,mul_inv_cancel_right]
  · rw [rev] at t
    exact (opposed_run_excluded pos e t long).elim
  · rw [rev] at t
    exact (opposed_run_excluded pos e t back).elim
  obtain ⟨rfl,z,k⟩ := common_run_shift pos e t back (f.trans w.symm)
  refine ⟨rfl,a+z-c,?_⟩
  rw [zpow_sub,zpow_add,← mul_assoc,← mul_assoc,← k,mul_inv_cancel_right]

theorem distinct_tracks {u v : Words} (pos : 0 < b)
    (l : vertex u ∈ track i b g) (r : vertex v ∈ track i b g)
    (l' : vertex u ∈ track j b h) (r' : vertex v ∈ track j b h)
    (different : track i b g ≠ track j b h) : steps u v < 20*b := by
  by_contra! long
  obtain ⟨rfl,z,rfl⟩ := twenty_recognition pos l r l' r' long
  exact different (track_advance z).symm

end Engel.Cayley
