import StripAutomaton
import ChoiceCertificates
import AutomatonData3
import ForestCertificates3
import PrimitiveCertificates3
import EndpointCertificates3

namespace OMA.S_oeis_a400778
open A400778Research

theorem transition_outcome_3 (s : Fin 6) (x : Fin 32) :
    NumericOutcome 3 (state3 s) x.val ((step3 s x).map state3) := by
  rw [transition_state_3]
  exact outcomeCheck_sound (n := 3) (transitionForest3 s.val x.val) _
    (transition_root_3 s x) (transition_forests_3 s x).2

noncomputable def automaton3 : StripAutomaton 3 6 4 32 where
  positive := by decide
  state := state3
  initialChoice := firstChoiceEquiv3
  columnChoice := maskChoiceEquiv3
  start := start3
  step := step3
  accept := accept3
  initial_valid x := by
    change Represents (k := 1) (by decide) (firstChoice 3 x.val) (state3 (start3 x))
    rw [initial_state_3]
    exact represents_first _ (firstForest3 x.val) (first_root_3 x) (first_forests_3 x).2
  step_valid k hk p s x hs hm := by
    have out := transition_outcome_3 s x
    cases h : step3 s x with
    | none =>
      simp only [h, Option.map_none] at out ⊢
      exact represents_step_none hk p (state3 s) x.val hs hm out
    | some t =>
      simp only [h, Option.map_some] at out ⊢
      exact represents_step_some hk p (state3 s) (state3 t) x.val hs hm out
  closing_valid s := by
    simpa only [state3, accept3, decide_eq_true_eq] using closing_accepted_3 s

theorem literal_transfer_3 (j : ℕ) : (T 3 (j + 1) : ℤ) = f3 j := by
  exact automaton3.T_eq_evolve m3 v3 w3
    initial_count_3 transition_count_3 closing_count_3 j

#print axioms literal_transfer_3
end OMA.S_oeis_a400778
