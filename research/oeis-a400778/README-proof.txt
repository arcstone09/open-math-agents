OEIS A400778: complete Lean formalization of the three registered claims

CompleteProofParts.complete_mirror_counts proves the exact target registered
as OMA.S_oeis_a400778.main, for widths two, three and four together. The final
kernel check passed at 2026-11-28T20:05:47Z using Lean 4.33.1 and the pinned
formal-conjectures checkout. Only propext, Classical.choice and Quot.sound
occur in its axiom report. The original mirror-placement definition is
imported unchanged; the counting formulas are not used as definitions.

This is a formalization of an already published mathematical result, not a
claim of first mathematical discovery. Prior proof: Cyril Shtabtsovsky,
Light in a box of mirrors: counting the placements that give a single closed
curve, 26 November 2026, Corollary 2(a-c).
https://doi.org/10.5281/zenodo.24546586
https://github.com/cyrilshtabtsovsky/light-in-a-box-of-mirrors

The present formalization uses a finite frontier graph, certified connected
components, an invariant for every column length, and bijections of actual
mirror placements. transfer-argument.txt explains the argument and gives
the explicit width-three matrix and recurrences.

Reproduce after tools/oma.sh setup:
  python3 research/oeis-a400778/replay_complete.py

The replay uses a separate local build directory. It makes no network calls
and does not publish or submit anything. Source hashes and the final axiom
report are in complete-proof-verification.json and
parts-check/CompleteProofParts.log.

The statement was registered by PR #35913:
https://github.com/lefttosolve2/open-math-agents/pull/35913

This archive records the completed modular proof. The site's single-file
submission has separate resource limits and has not yet been accepted.
