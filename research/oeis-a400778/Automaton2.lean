import StripAutomaton
import ChoiceCertificates
import AutomatonData2
import ForestCertificates2
import PrimitiveCertificates2
import EndpointCertificates2

namespace OMA.S_oeis_a400778
open A400778Research

theorem transition_outcome_2 (s : Fin 2) (x : Fin 8) :
    NumericOutcome 2 (state2 s) x.val ((step2 s x).map state2) := by
  rw [transition_state_2]
  exact outcomeCheck_sound (n := 2) (transitionForest2 s.val x.val) _
    (transition_root_2 s x) (transition_forests_2 s x).2

noncomputable def automaton2 : StripAutomaton 2 2 2 8 where
  positive := by decide
  state := state2
  initialChoice := firstChoiceEquiv2
  columnChoice := maskChoiceEquiv2
  start := start2
  step := step2
  accept := accept2
  initial_valid x := by
    change Represents (k := 1) (by decide) (firstChoice 2 x.val) (state2 (start2 x))
    rw [initial_state_2]
    exact represents_first _ (firstForest2 x.val) (first_root_2 x) (first_forests_2 x).2
  step_valid k hk p s x hs hm := by
    have out := transition_outcome_2 s x
    cases h : step2 s x with
    | none =>
      simp only [h, Option.map_none] at out ⊢
      exact represents_step_none hk p (state2 s) x.val hs hm out
    | some t =>
      simp only [h, Option.map_some] at out ⊢
      exact represents_step_some hk p (state2 s) (state2 t) x.val hs hm out
  closing_valid s := by
    simpa only [state2, accept2, decide_eq_true_eq] using closing_accepted_2 s

theorem literal_transfer_2 (j : ℕ) : (T 2 (j + 1) : ℤ) = f2 j := by
  exact automaton2.T_eq_evolve m2 v2 w2
    initial_count_2 transition_count_2 closing_count_2 j

#print axioms literal_transfer_2
end OMA.S_oeis_a400778
