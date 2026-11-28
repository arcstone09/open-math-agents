import Symmetry
import Chunk0

namespace A097399Research

theorem normalized_bounds (tail : List ℤ)
    (ht : tail.Perm [-3,-2,-1,0,1,2,3,4]) : bounds (-4 :: tail) = true := by
  have hl : tail.length = 8 := by simpa using ht.length_eq
  have hc := checkTree_sound 8 [-4] [-3,-2,-1,0,1,2,3,4] tail ht hl A097399Numeric.chunk_0
  rw [numeric_bounds_eq] at hc
  exact hc

theorem finite_certificate : Certificate := by
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨tail, ht, heq⟩ := normalize l (List.mem_permutations.mp hl)
  rw [heq]
  exact normalized_bounds tail ht

theorem formula (n : ℕ) : a n = answer n :=
  formula_from_certificate finite_certificate n

#print axioms finite_certificate
#print axioms formula
end A097399Research
