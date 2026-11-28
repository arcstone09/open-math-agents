import StateData
import MatrixCertificates
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_oeis_a400778
open A400778Research

def state4 (s : Fin 24) : List ℕ := states4.getD s.val []
def start4 (x : Fin 8) : Fin 24 :=
  ⟨((firstTags4.getD x.val none).getD 0) % 24, Nat.mod_lt _ (by decide)⟩
def step4 (s : Fin 24) (x : Fin 128) : Option (Fin 24) :=
  ((tags4.getD s.val []).getD x.val none).map
    (fun j => ⟨j % 24, Nat.mod_lt _ (by decide)⟩)
def accept4 (s : Fin 24) : Bool := decide (w4 s = 1)

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem initial_state_4 : ∀ x : Fin 8,
    state4 (start4 x) = states4.getD ((firstTags4.getD x.val none).getD 0) [] := by decide +kernel

theorem transition_state_4 : ∀ s : Fin 24, ∀ x : Fin 128,
    (step4 s x).map state4 =
      (((tags4.getD s.val []).getD x.val none).map (fun j => states4.getD j [])) := by decide +kernel

theorem initial_count_4 : ∀ s : Fin 24,
    (Nat.card {x : Fin 8 // start4 x = s} : ℤ) = v4 s := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem transition_count_4 : ∀ s t : Fin 24,
    (Nat.card {x : Fin 128 // step4 s x = some t} : ℤ) = m4 s t := by
  intro s t
  simp only [Nat.card_eq_fintype_card]
  fin_cases s <;> fin_cases t <;> decide +kernel

theorem closing_count_4 : ∀ s : Fin 24,
    (if accept4 s then (1 : ℤ) else 0) = w4 s := by decide +kernel

#print axioms initial_count_4
#print axioms transition_count_4
#print axioms closing_count_4
end OMA.S_oeis_a400778
