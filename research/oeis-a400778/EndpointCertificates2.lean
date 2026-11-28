import FirstGraphs
import ClosureGraphs

namespace OMA.S_oeis_a400778
open A400778Research

def firstForestData2 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 11, 12, 13, 14, 15, 3], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 11, 12, 13, 14, 15, 8], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])]

def firstForest2 (m : ℕ) : ComponentForest (Fin 16) :=
  forestFromData (firstForestData2.getD m ([], [], []))

def closingForestData2 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2], [0, 0, 2, 2], [0, 1, 0, 1]),
    ([0, 0, 0, 0], [0, 0, 0, 2], [0, 1, 1, 2])]

def closingForest2 (i : ℕ) : ComponentForest (Fin 4) :=
  forestFromData (closingForestData2.getD i ([], [], []))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem first_edges_2 : ∀ m : Fin 2, ∀ a b : Fin 16,
    firstGraph 2 m.val a b ↔ edgeRelation (firstEdges 2 m.val) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem first_forests_2 : ∀ m : Fin 2,
    validListForest (firstEdges 2 m.val) (firstForest2 m.val) ∧
      firstOutcomeCheck (n := 2) (firstForest2 m.val)
        (states2.getD ((firstTags2.getD m.val none).getD 0) []) := by
  intro m
  fin_cases m <;> unfold validListForest firstOutcomeCheck <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem closing_edges_2 : ∀ i : Fin 2, ∀ a b : Fin 4,
    closingGraph 2 (states2.getD i.val []) a b ↔
      a = b ∨ edgeRelation (closingEdges 2 (states2.getD i.val [])) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem closing_forests_2 : ∀ i : Fin 2,
    validListForest (closingEdges 2 (states2.getD i.val [])) (closingForest2 i.val) ∧
      ((∀ a b : Fin 4, (closingForest2 i.val).root a = (closingForest2 i.val).root b) ↔
        w2 i = 1) := by decide +kernel

theorem first_root_2 (m : Fin 2) (a b : Fin 16) :
    Relation.EqvGen (firstGraph 2 m.val) a b ↔
      (firstForest2 m.val).root a = (firstForest2 m.val).root b :=
  firstGraph_roots _ (first_edges_2 m) (first_forests_2 m).1 a b

theorem closing_accepted_2 (i : Fin 2) :
    (∀ a b : Fin 4, Relation.EqvGen (closingGraph 2 (states2.getD i.val [])) a b) ↔
      w2 i = 1 := by
  have h := (closingForest2 i.val).connected_iff
    (validListForest_sound _ _ (closing_forests_2 i).1)
  simp only [closing_connectivity_iff (n := 2) (closing_edges_2 i), h]
  exact (closing_forests_2 i).2

#print axioms first_forests_2
#print axioms closing_accepted_2
end OMA.S_oeis_a400778
