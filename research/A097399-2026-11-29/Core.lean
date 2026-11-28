import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace A097399Research

def offsets : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]

def matrix (n : ℤ) (l : List ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  fun i j => n + l.getD (3 * i.val + j.val) 0

def det (n : ℤ) (l : List ℤ) : ℤ :=
  let a := n + l.getD 0 0
  let b := n + l.getD 1 0
  let c := n + l.getD 2 0
  let d := n + l.getD 3 0
  let e := n + l.getD 4 0
  let f := n + l.getD 5 0
  let g := n + l.getD 6 0
  let h := n + l.getD 7 0
  let i := n + l.getD 8 0
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

theorem det_eq_matrix (n : ℤ) (l : List ℤ) : det n l = (matrix n l).det := by
  simp [det, matrix, Matrix.det_fin_three]
  ring

def slope (l : List ℤ) : ℤ := det 1 l - det 0 l

theorem affine (n : ℤ) (l : List ℤ) : det n l = n * slope l + det 0 l := by
  simp only [slope, det]
  ring

def bounds (l : List ℤ) : Bool :=
  let b := det 0 l
  let s := slope l
  decide (b ≤ 86 ∧ s+b ≤ 104 ∧ 2*s+b ≤ 172 ∧ 12*s+b ≤ 972 ∧ s ≤ 81)


def Certificate : Prop := offsets.permutations.all bounds = true

def answer (n : ℕ) : ℤ :=
  if n = 0 then 86 else if n = 1 then 104 else if n ≤ 12 then 80*n+12 else 81*n

theorem upper_from_certificate (hc : Certificate) (n : ℕ) (l : List ℤ)
    (hl : l.Perm offsets) : det n l ≤ answer n := by
  have hb : bounds l = true := List.all_eq_true.mp hc l (List.mem_permutations.mpr hl)
  have h : det 0 l ≤ 86 ∧ slope l + det 0 l ≤ 104 ∧
      2*slope l + det 0 l ≤ 172 ∧ 12*slope l + det 0 l ≤ 972 ∧ slope l ≤ 81 := by
    simpa only [bounds, decide_eq_true_eq] using hb
  rw [affine]
  unfold answer
  split_ifs with h0 h1 h12
  · subst n; norm_num; exact h.1
  · subst n; norm_num; exact h.2.1
  · have hn2 : (2 : ℤ) ≤ n := by omega
    have hn12 : (n : ℤ) ≤ 12 := by omega
    have hleft := mul_nonneg (sub_nonneg.mpr hn2) (sub_nonneg.mpr h.2.2.2.1)
    have hright := mul_nonneg (sub_nonneg.mpr hn12) (sub_nonneg.mpr h.2.2.1)
    nlinarith
  · have hn12 : (12 : ℤ) ≤ n := by omega
    have hm := mul_nonneg (sub_nonneg.mpr hn12) (sub_nonneg.mpr h.2.2.2.2)
    nlinarith [h.2.2.2.1]

def w0 : List ℤ := [-4,-3,0,1,-1,4,-2,3,2]
def w1 : List ℤ := [-4,-3,1,2,-1,3,-2,4,0]
def w2 : List ℤ := [-4,-1,3,2,-3,1,0,4,-2]
def w3 : List ℤ := [-4,-1,2,3,-3,0,1,4,-2]

theorem w0_perm : w0.Perm offsets := by decide
theorem w1_perm : w1.Perm offsets := by decide
theorem w2_perm : w2.Perm offsets := by decide
theorem w3_perm : w3.Perm offsets := by decide

theorem w0_det (n : ℤ) : det n w0 = 4*n+86 := by
  simp [det, w0]; ring
theorem w1_det (n : ℤ) : det n w1 = 32*n+72 := by
  simp [det, w1]; ring
theorem w2_det (n : ℤ) : det n w2 = 80*n+12 := by
  simp [det, w2]; ring
theorem w3_det (n : ℤ) : det n w3 = 81*n := by
  simp [det, w3]; ring

theorem attained (n : ℕ) : ∃ l, l.Perm offsets ∧ det n l = answer n := by
  unfold answer
  split_ifs with h0 h1 h12
  · subst n; exact ⟨w0, w0_perm, by simpa using w0_det 0⟩
  · subst n; exact ⟨w1, w1_perm, by simpa using w1_det 1⟩
  · exact ⟨w2, w2_perm, w2_det n⟩
  · exact ⟨w3, w3_perm, w3_det n⟩

def arrangements : Finset (List ℤ) := offsets.permutations.toFinset

theorem arrangements_nonempty : arrangements.Nonempty := by
  refine ⟨offsets, ?_⟩
  simp only [arrangements, List.mem_toFinset, List.mem_permutations]
  exact List.Perm.refl _

def a (n : ℕ) : ℤ :=
  arrangements.sup' arrangements_nonempty (fun l => (matrix n l).det)

theorem formula_from_certificate (hc : Certificate) (n : ℕ) : a n = answer n := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro l hl
    rw [← det_eq_matrix]
    exact upper_from_certificate hc n l (List.mem_permutations.mp (List.mem_toFinset.mp hl))
  · obtain ⟨l, hl, hd⟩ := attained n
    have hm : l ∈ arrangements := List.mem_toFinset.mpr (List.mem_permutations.mpr hl)
    have hh := Finset.le_sup' (fun l => (matrix (n : ℤ) l).det) hm
    change (matrix (n : ℤ) l).det ≤ a n at hh
    rw [← det_eq_matrix, hd] at hh
    exact hh

-- Coefficient of (86-68X+50X²+12X³+X¹³)/(1-X)².
def gfCoefficient (n : ℕ) : ℤ :=
  86*((n : ℤ)+1) - (if 1 ≤ n then 68*(n : ℤ) else 0) +
  (if 2 ≤ n then 50*((n : ℤ)-1) else 0) +
  (if 3 ≤ n then 12*((n : ℤ)-2) else 0) +
  (if 13 ≤ n then (n : ℤ)-12 else 0)

theorem generating_coefficients (n : ℕ) : gfCoefficient n = answer n := by
  unfold gfCoefficient answer
  split_ifs <;> omega

#print axioms affine
#print axioms formula_from_certificate
#print axioms generating_coefficients

end A097399Research
