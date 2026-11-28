import FirstGraphs
import TransitionSemantics
import ClosureGraphs

namespace OMA.S_oeis_a400778
open A400778Research

theorem represents_first {n mask : ℕ} (s : List ℕ)
    (c : ComponentForest (Fin (8 * n)))
    (roots : ∀ a b, Relation.EqvGen (firstGraph n mask) a b ↔ c.root a = c.root b)
    (checked : firstOutcomeCheck c s) :
    Represents (k := 1) (by decide) (firstChoice n mask) s := by
  have final (b : Fin n × Bool) :
      (flagNumberEquiv n).symm (firstFinalVertex (endNumberEquiv n b)) =
        eastFlag (k := 1) (by decide) b := by
    rw [← first_finalVertex_eq, Equiv.symm_apply_apply]
  constructor
  · intro f
    obtain ⟨b, hb⟩ := checked.1 (flagNumberEquiv n f)
    let e := (endNumberEquiv n).symm b
    have he : endNumberEquiv n e = b := (endNumberEquiv n).apply_symm_apply b
    have h := (first_numeric_connectivity n mask _ _).mpr ((roots _ _).mpr hb)
    rw [Equiv.symm_apply_apply, ← he, final] at h
    exact ⟨eastFlag (k := 1) (by decide) e, by simp only [midpoint_eastFlag], h⟩
  · intro a b
    have h := (first_numeric_connectivity n mask
      (firstFinalVertex (endNumberEquiv n a)) (firstFinalVertex (endNumberEquiv n b))).trans
        ((roots _ _).trans (checked.2 (endNumberEquiv n a) (endNumberEquiv n b)))
    rw [final, final] at h
    simpa only [oldBoundaryRelation, stateEndRelation, Equiv.apply_eq_iff_eq] using h

theorem represented_singleLoop {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) (s : List ℕ) (rep : Represents hk p s) :
    singleLoop p ↔ ∀ a b : Fin (2 * n), Relation.EqvGen (closingGraph n s) a b := by
  rw [singleLoop_iff_boundary hn hk p, and_iff_right rep.1]
  have he : oldBoundaryRelation hk p = stateEndRelation s := by
    funext a b
    exact propext (rep.2 a b)
  rw [he]
  exact closing_all_iff_numeric n s

#print axioms represents_first
#print axioms represented_singleLoop
end OMA.S_oeis_a400778
