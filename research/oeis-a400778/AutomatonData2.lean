import StateData
import MatrixCertificates
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.S_oeis_a400778
open A400778Research

def state2 (s : Fin 2) : List ℕ := states2.getD s.val []
def start2 (x : Fin 2) : Fin 2 :=
  ⟨((firstTags2.getD x.val none).getD 0) % 2, Nat.mod_lt _ (by decide)⟩
def step2 (s : Fin 2) (x : Fin 8) : Option (Fin 2) :=
  ((tags2.getD s.val []).getD x.val none).map
    (fun j => ⟨j % 2, Nat.mod_lt _ (by decide)⟩)
def accept2 (s : Fin 2) : Bool := decide (w2 s = 1)

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem initial_state_2 : ∀ x : Fin 2,
    state2 (start2 x) = states2.getD ((firstTags2.getD x.val none).getD 0) [] := by decide +kernel

theorem transition_state_2 : ∀ s : Fin 2, ∀ x : Fin 8,
    (step2 s x).map state2 =
      (((tags2.getD s.val []).getD x.val none).map (fun j => states2.getD j [])) := by decide +kernel

theorem initial_count_2 : ∀ s : Fin 2,
    (Nat.card {x : Fin 2 // start2 x = s} : ℤ) = v2 s := by
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

theorem transition_count_2 : ∀ s t : Fin 2,
    (Nat.card {x : Fin 8 // step2 s x = some t} : ℤ) = m2 s t := by
  intro s t
  simp only [Nat.card_eq_fintype_card]
  fin_cases s <;> fin_cases t <;> decide +kernel

theorem closing_count_2 : ∀ s : Fin 2,
    (if accept2 s then (1 : ℤ) else 0) = w2 s := by decide +kernel

#print axioms initial_count_2
#print axioms transition_count_2
#print axioms closing_count_2
end OMA.S_oeis_a400778
