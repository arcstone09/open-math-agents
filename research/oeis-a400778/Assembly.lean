import GeometryBridge
import MatrixCertificates

/-!
Conditional assembly only. The three geometry-to-count hypotheses below are
not proved here. This is not OMA.solution and is not a solution submission.
It records the precise remaining interface, while checking all index ranges,
natural-number subtraction, and the full three-claim target.
-/

namespace A400778Research

open OMA.S_oeis_a400778

theorem full_target_of_geometry_counts
    (widthTwo : ∀ k : ℕ, 1 ≤ k → (T 2 k : ℤ) = f2 (k - 1))
    (widthThree : ∀ k : ℕ, 1 ≤ k → (T 3 k : ℤ) = f3 (k - 1))
    (widthFour : ∀ k : ℕ, 1 ≤ k → (T 4 k : ℤ) = f4 (k - 1)) :
    type_of% @OMA.S_oeis_a400778.main := by
  have hf3 : ∀ k, f3 k = scaledA001353 k :=
    scaledA001353_unique f3 (by decide) (by decide) f3_recurrence
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have h : (T 2 k : ℤ) = 4 ^ (k - 1) :=
      (widthTwo k hk).trans (f2_formula (k - 1))
    exact_mod_cast h
  · intro k hk
    have h := (widthThree k hk).trans (hf3 (k - 1))
    have hidx : k - 1 + 1 = k := by omega
    simp only [scaledA001353, hidx] at h
    exact_mod_cast h
  · intro k hk
    have h := f4_recurrence (k - 3)
    have hidx₀ : k - 3 + 2 = k - 1 := by omega
    have hidx₁ : k - 3 + 1 = k - 2 := by omega
    have hsub₁ : k - 1 - 1 = k - 2 := by omega
    have hsub₂ : k - 2 - 1 = k - 3 := by omega
    rw [hidx₀, hidx₁] at h
    have h₀ := widthFour k (by omega)
    have h₁ := widthFour (k - 1) (by omega)
    have h₂ := widthFour (k - 2) (by omega)
    rw [hsub₁] at h₁
    rw [hsub₂] at h₂
    rw [← h₀, ← h₁, ← h₂] at h
    exact_mod_cast h

#print axioms full_target_of_geometry_counts

end A400778Research
