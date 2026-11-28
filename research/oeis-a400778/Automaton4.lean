import StripAutomaton
import ChoiceCertificates
import AutomatonData4
import PackedForestCertificates4
import PrimitiveCertificates4
import EndpointCertificates4

namespace OMA.S_oeis_a400778
open A400778Research

theorem transition_outcome_4 (s : Fin 24) (x : Fin 128) :
    NumericOutcome 4 (state4 s) x.val ((step4 s x).map state4) := by
  rw [transition_state_4]
  exact outcomeCheck_sound (n := 4) (transitionForest4 s.val x.val) _
    (transition_root_4 s x (primitive_graph_4 x)) (transition_forests_4 s x).2

noncomputable def automaton4 : StripAutomaton 4 24 8 128 where
  positive := by decide
  state := state4
  initialChoice := firstChoiceEquiv4
  columnChoice := maskChoiceEquiv4
  start := start4
  step := step4
  accept := accept4
  initial_valid x := by
    change Represents (k := 1) (by decide) (firstChoice 4 x.val) (state4 (start4 x))
    rw [initial_state_4]
    exact represents_first _ (firstForest4 x.val) (first_root_4 x) (first_forests_4 x).2
  step_valid k hk p s x hs hm := by
    have out := transition_outcome_4 s x
    cases h : step4 s x with
    | none =>
      simp only [h, Option.map_none] at out ⊢
      exact represents_step_none hk p (state4 s) x.val hs hm out
    | some t =>
      simp only [h, Option.map_some] at out ⊢
      exact represents_step_some hk p (state4 s) (state4 t) x.val hs hm out
  closing_valid s := by
    simpa only [state4, accept4, decide_eq_true_eq] using closing_accepted_4 s

theorem literal_transfer_4 (j : ℕ) : (T 4 (j + 1) : ℤ) = f4 j := by
  exact automaton4.T_eq_evolve m4 v4 w4
    initial_count_4 transition_count_4 closing_count_4 j

#print axioms literal_transfer_4
end OMA.S_oeis_a400778
