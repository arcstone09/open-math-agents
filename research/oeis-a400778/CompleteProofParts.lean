import Automaton2
import Automaton3
import Automaton4
import Assembly

/-! Intended final assembly of the unconditional counting results.
This source is not a verified solution until the entire dependency tree and
the submission file have successfully passed the pinned Lean checker. -/

namespace OMA.S_oeis_a400778

theorem complete_mirror_counts : type_of% @main := by
  apply A400778Research.full_target_of_geometry_counts
  · intro k hk
    have h := literal_transfer_2 (k - 1)
    simpa only [Nat.sub_add_cancel hk] using h
  · intro k hk
    have h := literal_transfer_3 (k - 1)
    simpa only [Nat.sub_add_cancel hk] using h
  · intro k hk
    have h := literal_transfer_4 (k - 1)
    simpa only [Nat.sub_add_cancel hk] using h

#print axioms complete_mirror_counts
end OMA.S_oeis_a400778
