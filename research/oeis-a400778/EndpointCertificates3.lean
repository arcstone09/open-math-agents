import FirstGraphs
import ClosureGraphs

namespace OMA.S_oeis_a400778
open A400778Research

def firstForestData3 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 10, 10, 2, 2, 2, 2, 2, 2, 10, 10, 10, 10, 10, 10], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 10, 10, 13, 14, 15, 3, 12, 16, 19, 20, 21, 22, 23, 11], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 0, 1, 5, 4, 3, 2, 6, 7, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 10, 10, 8, 8, 8, 8, 8, 8, 10, 10, 10, 10, 10, 10], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 10, 10, 13, 14, 15, 8, 12, 16, 19, 20, 21, 22, 23, 11], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2]),
    ([0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 16, 16, 16, 16, 16, 16, 16, 16], [0, 0, 2, 2, 5, 6, 7, 0, 4, 8, 11, 12, 13, 14, 15, 3, 16, 16, 19, 20, 21, 22, 23, 16], [0, 1, 0, 1, 4, 3, 2, 1, 5, 6, 7, 6, 5, 4, 3, 2, 0, 1, 6, 5, 4, 3, 2, 1]),
    ([0, 0, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 16, 16], [0, 0, 3, 4, 5, 6, 7, 0, 8, 8, 11, 12, 13, 14, 15, 8, 16, 16, 19, 20, 21, 22, 23, 16], [0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1, 0, 1, 6, 5, 4, 3, 2, 1])]

def firstForest3 (m : ℕ) : ComponentForest (Fin 24) :=
  forestFromData (firstForestData3.getD m ([], [], []))

def closingForestData3 : List (List ℕ × List ℕ × List ℕ) :=
  [([0, 0, 2, 2, 4, 4], [0, 0, 2, 2, 4, 4], [0, 1, 0, 1, 0, 1]),
    ([0, 0, 2, 2, 2, 2], [0, 0, 2, 2, 2, 4], [0, 1, 0, 1, 1, 2]),
    ([0, 0, 0, 0, 4, 4], [0, 0, 0, 2, 4, 4], [0, 1, 1, 2, 0, 1]),
    ([0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 1, 3], [0, 1, 1, 2, 2, 3]),
    ([0, 0, 0, 0, 0, 0], [0, 0, 4, 1, 5, 0], [0, 1, 3, 2, 2, 1]),
    ([0, 0, 2, 2, 0, 0], [0, 0, 2, 2, 5, 0], [0, 1, 0, 1, 2, 1])]

def closingForest3 (i : ℕ) : ComponentForest (Fin 6) :=
  forestFromData (closingForestData3.getD i ([], [], []))

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem first_edges_3 : ∀ m : Fin 4, ∀ a b : Fin 24,
    firstGraph 3 m.val a b ↔ edgeRelation (firstEdges 3 m.val) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem first_forests_3 : ∀ m : Fin 4,
    validListForest (firstEdges 3 m.val) (firstForest3 m.val) ∧
      firstOutcomeCheck (n := 3) (firstForest3 m.val)
        (states3.getD ((firstTags3.getD m.val none).getD 0) []) := by
  intro m
  fin_cases m <;> unfold validListForest firstOutcomeCheck <;> decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem closing_edges_3 : ∀ i : Fin 6, ∀ a b : Fin 6,
    closingGraph 3 (states3.getD i.val []) a b ↔
      a = b ∨ edgeRelation (closingEdges 3 (states3.getD i.val [])) a b := by decide +kernel

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 32768 in
theorem closing_forests_3 : ∀ i : Fin 6,
    validListForest (closingEdges 3 (states3.getD i.val [])) (closingForest3 i.val) ∧
      ((∀ a b : Fin 6, (closingForest3 i.val).root a = (closingForest3 i.val).root b) ↔
        w3 i = 1) := by decide +kernel

theorem first_root_3 (m : Fin 4) (a b : Fin 24) :
    Relation.EqvGen (firstGraph 3 m.val) a b ↔
      (firstForest3 m.val).root a = (firstForest3 m.val).root b :=
  firstGraph_roots _ (first_edges_3 m) (first_forests_3 m).1 a b

theorem closing_accepted_3 (i : Fin 6) :
    (∀ a b : Fin 6, Relation.EqvGen (closingGraph 3 (states3.getD i.val [])) a b) ↔
      w3 i = 1 := by
  have h := (closingForest3 i.val).connected_iff
    (validListForest_sound _ _ (closing_forests_3 i).1)
  simp only [closing_connectivity_iff (n := 3) (closing_edges_3 i), h]
  exact (closing_forests_3 i).2

#print axioms first_forests_3
#print axioms closing_accepted_3
end OMA.S_oeis_a400778
