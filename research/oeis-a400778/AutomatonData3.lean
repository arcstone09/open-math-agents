import StateData
import MatrixCertificates
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_oeis_a400778
open A400778Research

def state3 (s : Fin 6) : List ℕ := states3.getD s.val []
def start3 (x : Fin 4) : Fin 6 :=
  ⟨((firstTags3.getD x.val none).getD 0) % 6, Nat.mod_lt _ (by decide)⟩
def step3 (s : Fin 6) (x : Fin 32) : Option (Fin 6) :=
  ((tags3.getD s.val []).getD x.val none).map
    (fun j => ⟨j % 6, Nat.mod_lt _ (by decide)⟩)
def accept3 (s : Fin 6) : Bool := decide (w3 s = 1)

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem initial_state_3 : ∀ x : Fin 4,
    state3 (start3 x) = states3.getD ((firstTags3.getD x.val none).getD 0) [] := by decide +kernel

theorem transition_state_3 : ∀ s : Fin 6, ∀ x : Fin 32,
    (step3 s x).map state3 =
      (((tags3.getD s.val []).getD x.val none).map (fun j => states3.getD j [])) := by decide +kernel

theorem initial_count_3 : ∀ s : Fin 6,
    (Nat.card {x : Fin 4 // start3 x = s} : ℤ) = v3 s := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem transition_count_3 : ∀ s t : Fin 6,
    (Nat.card {x : Fin 32 // step3 s x = some t} : ℤ) = m3 s t := by
  intro s t
  simp only [Nat.card_eq_fintype_card]
  fin_cases s <;> fin_cases t <;> decide +kernel

theorem closing_count_3 : ∀ s : Fin 6,
    (if accept3 s then (1 : ℤ) else 0) = w3 s := by decide +kernel

#print axioms initial_count_3
#print axioms transition_count_3
#print axioms closing_count_3
end OMA.S_oeis_a400778
