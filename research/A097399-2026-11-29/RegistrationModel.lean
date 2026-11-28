import Core

namespace OMA.S_oeis_a097399

def offsets : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

def arrangements : Finset (List ℤ) := offsets.permutations.toFinset


def matrix (n : ℕ) (l : List ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => (n : ℤ) + l.getD (3 * i.val + j.val) 0

def a (n : ℕ) : ℤ := arrangements.sup' (by
    refine ⟨offsets, ?_⟩
    simp only [arrangements, List.mem_toFinset, List.mem_permutations]
    exact List.Perm.refl _) (fun l => (matrix n l).det)


end OMA.S_oeis_a097399
