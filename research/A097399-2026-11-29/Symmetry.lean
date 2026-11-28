import Core
import Numeric


namespace A097399Research

theorem fastSlope_eq (l : List ℤ) : A097399Numeric.fastSlope l = slope l := by
  simp only [A097399Numeric.fastSlope, slope, det]
  ring

theorem numeric_bounds_eq (l : List ℤ) : A097399Numeric.bounds l = bounds l := by
  simp only [A097399Numeric.bounds, bounds, fastSlope_eq]
  rfl

abbrev checkTree := A097399Numeric.checkTree

theorem checkTree_sound (k : ℕ) (acc rest suffix : List ℤ)
    (hp : suffix.Perm rest) (hl : suffix.length = k)
    (hc : checkTree k acc rest = true) : A097399Numeric.bounds (acc ++ suffix) = true := by
  induction k generalizing acc rest suffix with
  | zero =>
    have hs : suffix = [] := List.length_eq_zero_iff.mp hl
    subst suffix
    simpa only [checkTree, A097399Numeric.checkTree, List.append_nil] using hc
  | succ k ih =>
    cases suffix with
    | nil => simp at hl
    | cons x xs =>
      have hx : x ∈ rest := hp.mem_iff.mp (by simp)
      have hperm : xs.Perm (rest.erase x) := by
        simpa only [List.erase_cons_head] using hp.erase x
      have hlen : xs.length = k := by simpa using hl
      have hchild := List.all_eq_true.mp hc x hx
      have result := ih (acc ++ [x]) (rest.erase x) xs hperm hlen hchild
      simpa only [List.append_assoc, List.singleton_append] using result



theorem det_rotation (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [d,e,f,g,h,i,a,b,c] := by
  simp [det]
  ring

theorem rotate_perm_01 (a b c d e f g h i : ℤ) :
    [b,c,a,e,f,d,h,i,g].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([1, 2, 0, 4, 5, 3, 7, 8, 6] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_01 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [b,c,a,e,f,d,h,i,g] := by
  simp [det]
  ring

theorem rotate_perm_02 (a b c d e f g h i : ℤ) :
    [c,a,b,f,d,e,i,g,h].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([2, 0, 1, 5, 3, 4, 8, 6, 7] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_02 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [c,a,b,f,d,e,i,g,h] := by
  simp [det]
  ring

theorem rotate_perm_10 (a b c d e f g h i : ℤ) :
    [d,e,f,g,h,i,a,b,c].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([3, 4, 5, 6, 7, 8, 0, 1, 2] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_10 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [d,e,f,g,h,i,a,b,c] := by
  simp [det]
  ring

theorem rotate_perm_11 (a b c d e f g h i : ℤ) :
    [e,f,d,h,i,g,b,c,a].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([4, 5, 3, 7, 8, 6, 1, 2, 0] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_11 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [e,f,d,h,i,g,b,c,a] := by
  simp [det]
  ring

theorem rotate_perm_12 (a b c d e f g h i : ℤ) :
    [f,d,e,i,g,h,c,a,b].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([5, 3, 4, 8, 6, 7, 2, 0, 1] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_12 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [f,d,e,i,g,h,c,a,b] := by
  simp [det]
  ring

theorem rotate_perm_20 (a b c d e f g h i : ℤ) :
    [g,h,i,a,b,c,d,e,f].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([6, 7, 8, 0, 1, 2, 3, 4, 5] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_20 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [g,h,i,a,b,c,d,e,f] := by
  simp [det]
  ring

theorem rotate_perm_21 (a b c d e f g h i : ℤ) :
    [h,i,g,b,c,a,e,f,d].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([7, 8, 6, 1, 2, 0, 4, 5, 3] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_21 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [h,i,g,b,c,a,e,f,d] := by
  simp [det]
  ring

theorem rotate_perm_22 (a b c d e f g h i : ℤ) :
    [i,g,h,c,a,b,f,d,e].Perm [a,b,c,d,e,f,g,h,i] := by
  have hperm : ([8, 6, 7, 2, 0, 1, 5, 3, 4] : List ℕ).Perm [0,1,2,3,4,5,6,7,8] := by decide
  simpa using hperm.map (fun k => ([a,b,c,d,e,f,g,h,i] : List ℤ).getD k 0)

theorem rotate_det_22 (n a b c d e f g h i : ℤ) :
    det n [a,b,c,d,e,f,g,h,i] = det n [i,g,h,c,a,b,f,d,e] := by
  simp [det]
  ring

theorem bounds_of_det_eq (l k : List ℤ)
    (h0 : det 0 l = det 0 k) (h1 : det 1 l = det 1 k) : bounds l = bounds k := by
  apply Bool.eq_iff_iff.mpr
  simp [bounds, slope, h0, h1]

-- Cyclic row and column permutations preserve the determinant and put -4 first.
theorem normalize_nine (a b c d e f g h i : ℤ)
    (hp : [a,b,c,d,e,f,g,h,i].Perm offsets) :
    ∃ tail, tail.Perm [-3,-2,-1,0,1,2,3,4] ∧
      bounds [a,b,c,d,e,f,g,h,i] = bounds (-4 :: tail) := by
  have hm : (-4 : ℤ) ∈ [a,b,c,d,e,f,g,h,i] := hp.mem_iff.mpr (by simp [offsets])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with ha | hb | hc | hd | he | hf | hg | hh | hi
  · subst a
    refine ⟨[b,c,d,e,f,g,h,i], ?_, ?_⟩
    · simpa only [offsets, List.erase_cons_head] using hp.erase (-4)
    · rfl
  · subst b
    refine ⟨[c,a,e,f,d,h,i,g], ?_, ?_⟩
    · have hrot := (rotate_perm_01 a (-4) c d e f g h i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_01 0 a (-4) c d e f g h i) (rotate_det_01 1 a (-4) c d e f g h i)
  · subst c
    refine ⟨[a,b,f,d,e,i,g,h], ?_, ?_⟩
    · have hrot := (rotate_perm_02 a b (-4) d e f g h i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_02 0 a b (-4) d e f g h i) (rotate_det_02 1 a b (-4) d e f g h i)
  · subst d
    refine ⟨[e,f,g,h,i,a,b,c], ?_, ?_⟩
    · have hrot := (rotate_perm_10 a b c (-4) e f g h i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_10 0 a b c (-4) e f g h i) (rotate_det_10 1 a b c (-4) e f g h i)
  · subst e
    refine ⟨[f,d,h,i,g,b,c,a], ?_, ?_⟩
    · have hrot := (rotate_perm_11 a b c d (-4) f g h i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_11 0 a b c d (-4) f g h i) (rotate_det_11 1 a b c d (-4) f g h i)
  · subst f
    refine ⟨[d,e,i,g,h,c,a,b], ?_, ?_⟩
    · have hrot := (rotate_perm_12 a b c d e (-4) g h i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_12 0 a b c d e (-4) g h i) (rotate_det_12 1 a b c d e (-4) g h i)
  · subst g
    refine ⟨[h,i,a,b,c,d,e,f], ?_, ?_⟩
    · have hrot := (rotate_perm_20 a b c d e f (-4) h i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_20 0 a b c d e f (-4) h i) (rotate_det_20 1 a b c d e f (-4) h i)
  · subst h
    refine ⟨[i,g,b,c,a,e,f,d], ?_, ?_⟩
    · have hrot := (rotate_perm_21 a b c d e f g (-4) i).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_21 0 a b c d e f g (-4) i) (rotate_det_21 1 a b c d e f g (-4) i)
  · subst i
    refine ⟨[g,h,c,a,b,f,d,e], ?_, ?_⟩
    · have hrot := (rotate_perm_22 a b c d e f g h (-4)).trans hp
      simpa only [offsets, List.erase_cons_head] using hrot.erase (-4)
    · exact bounds_of_det_eq _ _ (rotate_det_22 0 a b c d e f g h (-4)) (rotate_det_22 1 a b c d e f g h (-4))

theorem normalize (l : List ℤ) (hp : l.Perm offsets) :
    ∃ tail, tail.Perm [-3,-2,-1,0,1,2,3,4] ∧ bounds l = bounds (-4 :: tail) := by
  have hlen : l.length = 9 := by simpa [offsets] using hp.length_eq
  cases l with
  | nil => simp at hlen
  | cons a l =>
    cases l with
    | nil => simp at hlen
    | cons b l =>
      cases l with
      | nil => simp at hlen
      | cons c l =>
        cases l with
        | nil => simp at hlen
        | cons d l =>
          cases l with
          | nil => simp at hlen
          | cons e l =>
            cases l with
            | nil => simp at hlen
            | cons f l =>
              cases l with
              | nil => simp at hlen
              | cons g l =>
                cases l with
                | nil => simp at hlen
                | cons h l =>
                  cases l with
                  | nil => simp at hlen
                  | cons i l =>
                    have hl : l = [] := by
                      apply List.length_eq_zero_iff.mp
                      simpa using hlen
                    subst l
                    exact normalize_nine a b c d e f g h i hp

#print axioms normalize
end A097399Research
