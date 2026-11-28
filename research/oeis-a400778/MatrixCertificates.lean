import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact finite-matrix certificates. The identification with the literal mirror count
remains a separate obligation; these lemmas do not prove the original problem. -/

namespace A400778Research

open Matrix

def m2 : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 1;
    3, 3]

def v2 : Fin 2 → ℤ := ![1, 1]

def w2 : Fin 2 → ℤ := ![0, 1]

def m3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 1, 1, 0, 0;
    3, 3, 3, 3, 0, 0;
    3, 3, 3, 3, 0, 0;
    5, 5, 5, 5, 4, 4;
    6, 6, 6, 6, 2, 2;
    2, 2, 2, 2, 2, 2]

def v3 : Fin 6 → ℤ := ![1, 1, 1, 1, 0, 0]

def w3 : Fin 6 → ℤ := ![0, 0, 0, 1, 1, 0]

def m4 : Matrix (Fin 24) (Fin 24) ℤ :=
  !![1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, 5, 5, 5, 4, 4, 5, 5, 5, 5, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    6, 6, 6, 6, 2, 2, 6, 6, 6, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    3, 3, 3, 3, 0, 0, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    9, 9, 9, 9, 0, 0, 9, 9, 9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    5, 5, 5, 5, 0, 0, 5, 5, 5, 5, 0, 0, 4, 0, 4, 0, 0, 0, 4, 0, 4, 0, 0, 0;
    7, 7, 7, 7, 4, 4, 7, 7, 7, 7, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4;
    8, 8, 8, 8, 2, 2, 8, 8, 8, 8, 2, 2, 8, 2, 8, 2, 2, 2, 8, 2, 8, 2, 2, 2;
    4, 4, 4, 4, 2, 2, 4, 4, 4, 4, 2, 2, 0, 2, 0, 2, 2, 2, 0, 2, 0, 2, 2, 2;
    6, 6, 6, 6, 0, 0, 6, 6, 6, 6, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0;
    10, 10, 10, 10, 4, 4, 10, 10, 10, 10, 4, 4, 4, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1;
    2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0;
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1;
    4, 4, 4, 4, 0, 0, 4, 4, 4, 4, 0, 0, 4, 1, 4, 1, 1, 1, 4, 1, 4, 1, 1, 1;
    8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 4, 3, 4, 3, 3, 3, 4, 3, 4, 3, 3, 3;
    8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1;
    4, 4, 4, 4, 0, 0, 4, 4, 4, 4, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2;
    8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 4, 3, 4, 3, 3, 3, 4, 3, 4, 3, 3, 3;
    2, 2, 2, 2, 0, 0, 2, 2, 2, 2, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1, 1;
    6, 6, 6, 6, 0, 0, 6, 6, 6, 6, 0, 0, 0, 3, 0, 3, 3, 3, 0, 3, 0, 3, 3, 3]

def v4 : Fin 24 → ℤ := ![1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def w4 : Fin 24 → ℤ := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0]

def d4 : Fin 24 → ℤ := ![8, 8, 8, 8, (-16), (-16), 8, 8, 8, 8, (-16), (-16), (-16), 8, (-16), 8, 8, 8, (-16), 8, (-16), 8, 8, 8]

theorem matrix_two : v2 ᵥ* m2 = (4 : ℤ) • v2 := by decide

theorem matrix_three : (v3 ᵥ* m3) ᵥ* m3 + (16 : ℤ) • v3 = (16 : ℤ) • (v3 ᵥ* m3) := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem matrix_four : (v4 ᵥ* m4) ᵥ* m4 + (512 : ℤ) • v4 = (64 : ℤ) • (v4 ᵥ* m4) + d4 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem matrix_four_defect : d4 ᵥ* m4 = (2 : ℤ) • d4 := by decide

theorem matrix_four_closure : d4 ⬝ᵥ w4 = 0 := by decide

def evolve {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ) :
    ℕ → (Fin d → ℤ)
  | 0 => v
  | k + 1 => evolve M v k ᵥ* M

theorem evolve_add {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (u v : Fin d → ℤ)
    (k : ℕ) : evolve M (u + v) k = evolve M u k + evolve M v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih, add_vecMul]

theorem evolve_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ) (a : ℤ)
    (v : Fin d → ℤ) (k : ℕ) : evolve M (a • v) k = a • evolve M v k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih, smul_vecMul]

theorem evolve_step {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) (k : ℕ) : evolve M (v ᵥ* M) k = evolve M v (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evolve, ih]

theorem evolve_eigen {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → ℤ) (a : ℤ) (h : v ᵥ* M = a • v) (k : ℕ) :
    evolve M v k = a ^ k • v := by
  induction k with
  | zero => simp [evolve]
  | succ k ih => simp only [evolve, ih, smul_vecMul, h, smul_smul, pow_succ]

theorem transfer_recurrence {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
    (v w z : Fin d → ℤ) (a b c : ℤ)
    (h : (v ᵥ* M) ᵥ* M + b • v = a • (v ᵥ* M) + z)
    (hz : z ᵥ* M = c • z) (hzero : z ⬝ᵥ w = 0) (k : ℕ) :
    evolve M v (k + 2) ⬝ᵥ w + b * (evolve M v k ⬝ᵥ w) =
      a * (evolve M v (k + 1) ⬝ᵥ w) := by
  have h' := congrArg (fun x => evolve M x k) h
  simp only [evolve_add, evolve_smul, evolve_step] at h'
  have hz' := evolve_eigen M z c hz k
  have h'' := congrArg (fun x => x ⬝ᵥ w) h'
  rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
    hz', smul_dotProduct, hzero] at h''
  simpa only [smul_eq_mul, mul_zero, add_zero, Nat.add_assoc] using h''

def f2 (k : ℕ) : ℤ := evolve m2 v2 k ⬝ᵥ w2

def f3 (k : ℕ) : ℤ := evolve m3 v3 k ⬝ᵥ w3

def f4 (k : ℕ) : ℤ := evolve m4 v4 k ⬝ᵥ w4

theorem f2_formula (k : ℕ) : f2 k = 4 ^ k := by
  have h : v2 ⬝ᵥ w2 = 1 := by decide
  change evolve m2 v2 k ⬝ᵥ w2 = 4 ^ k
  rw [evolve_eigen m2 v2 4 matrix_two k, smul_dotProduct, h]
  simp

theorem f3_recurrence (k : ℕ) : f3 (k + 2) + 16 * f3 k = 16 * f3 (k + 1) := by
  apply transfer_recurrence m3 v3 w3 0 16 16 0
  · simpa using matrix_three
  · simp
  · simp

theorem f4_recurrence (k : ℕ) : f4 (k + 2) + 512 * f4 k = 64 * f4 (k + 1) := by
  exact transfer_recurrence m4 v4 w4 d4 64 512 2
    matrix_four matrix_four_defect matrix_four_closure k

#print axioms matrix_two
#print axioms matrix_three
#print axioms matrix_four
#print axioms matrix_four_defect
#print axioms matrix_four_closure
#print axioms f2_formula
#print axioms f3_recurrence
#print axioms f4_recurrence

end A400778Research
