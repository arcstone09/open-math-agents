import TransitionGraphs
import BoundaryClosure
import MatrixCertificates

namespace OMA.S_oeis_a400778

open A400778Research

def closingEdges (n : ℕ) (s : List ℕ) : List (ℕ × ℕ) :=
  stateEdges n s ++ (List.range n).map (fun r => (2 * r, 2 * r + 1))

def closingGraph (n : ℕ) (s : List ℕ) (a b : Fin (2 * n)) : Prop :=
  stateEndRelation s ((endNumberEquiv n).symm a) ((endNumberEquiv n).symm b) ∨
    reflectEnds ((endNumberEquiv n).symm a) ((endNumberEquiv n).symm b)

instance (n : ℕ) (s : List ℕ) (a b : Fin (2 * n)) : Decidable (closingGraph n s a b) := by
  unfold closingGraph stateEndRelation reflectEnds
  infer_instance

theorem closing_connectivity_iff {n : ℕ} {s : List ℕ}
    (edges : ∀ a b : Fin (2 * n), closingGraph n s a b ↔
      a = b ∨ edgeRelation (closingEdges n s) a b) (a b : Fin (2 * n)) :
    Relation.EqvGen (closingGraph n s) a b ↔
      Relation.EqvGen (edgeRelation (closingEdges n s)) a b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases (edges a b).mp h with rfl | he
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ he
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · exact Relation.EqvGen.mono (fun a b h => (edges a b).mpr (Or.inr h)) _ _

theorem closing_all_iff_numeric (n : ℕ) (s : List ℕ) :
    (∀ a b : Fin n × Bool,
      Relation.EqvGen (fun x y => stateEndRelation s x y ∨ reflectEnds x y) a b) ↔
        ∀ a b : Fin (2 * n), Relation.EqvGen (closingGraph n s) a b := by
  constructor
  · intro h a b
    exact (eqvGen_equiv_iff (endNumberEquiv n).symm _ a b).mp (h _ _)
  · intro h a b
    have he := (eqvGen_equiv_iff (endNumberEquiv n).symm
      (fun x y => stateEndRelation s x y ∨ reflectEnds x y)
      (endNumberEquiv n a) (endNumberEquiv n b)).mpr (h _ _)
    simpa only [Equiv.symm_apply_apply] using he

#print axioms closing_connectivity_iff
#print axioms closing_all_iff_numeric

end OMA.S_oeis_a400778
