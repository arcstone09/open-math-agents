import GeometricEncoding
import StateData

namespace OMA.S_oeis_a400778

open A400778Research

def stateEdges (n : ℕ) (s : List ℕ) : List (ℕ × ℕ) :=
  (List.range (2 * n)).filterMap fun i =>
    let j := s.getD i 0
    if i < j then some (i, j) else none

def transitionEdges (n : ℕ) (s : List ℕ) (mask : ℕ) : List (ℕ × ℕ) :=
  stateEdges n s ++ primitiveEdges n mask

def stateEndRelation {n : ℕ} (s : List ℕ) (a b : Fin n × Bool) : Prop :=
  a = b ∨ s.getD (endNumberEquiv n a).val 0 = (endNumberEquiv n b).val

def stateOldGraph (n : ℕ) (s : List ℕ) (a b : Fin (10 * n)) : Prop :=
  indexedOldRelation (stateEndRelation s) ((cutNumberEquiv n).symm a)
    ((cutNumberEquiv n).symm b)

instance (n : ℕ) (s : List ℕ) (a b : Fin (10 * n)) :
    Decidable (stateOldGraph n s a b) := by
  unfold stateOldGraph indexedOldRelation
  split <;> first | exact inferInstance | unfold stateEndRelation; infer_instance

def transitionGraph (n : ℕ) (s : List ℕ) (mask : ℕ) (a b : Fin (10 * n)) : Prop :=
  normalizedCutRelation (stateEndRelation s) (stepChoice n mask)
    ((cutNumberEquiv n).symm a) ((cutNumberEquiv n).symm b)

theorem transition_connectivity_iff {n mask : ℕ} {s : List ℕ}
    (old : ∀ a b : Fin (10 * n), stateOldGraph n s a b ↔
      (a = b ∧ a.val < 2 * n) ∨ edgeRelation (stateEdges n s) a b)
    (new : ∀ a b : Fin (10 * n), primitiveGraph n mask a b ↔
      edgeRelation (primitiveEdges n mask) a b) (a b : Fin (10 * n)) :
    Relation.EqvGen (transitionGraph n s mask) a b ↔
      Relation.EqvGen (edgeRelation (transitionEdges n s mask)) a b := by
  have edge : ∀ a b, transitionGraph n s mask a b ↔
      (a = b ∧ a.val < 2 * n) ∨ edgeRelation (transitionEdges n s mask) a b := by
    intro a b
    change (stateOldGraph n s a b ∨ primitiveGraph n mask a b) ↔ _
    rw [old, new]
    simp only [transitionEdges, edgeRelation, List.mem_append]
    tauto
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases (edge a b).mp h with ⟨rfl, _⟩ | he
      · exact Relation.EqvGen.refl _
      · exact Relation.EqvGen.rel _ _ he
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · exact Relation.EqvGen.mono (fun a b h => (edge a b).mpr (Or.inr h)) _ _

def finalVertex {n : ℕ} (b : Fin (2 * n)) : Fin (10 * n) :=
  ⟨2 * n + 8 * (b.val / 2) + (if b.val % 2 = 0 then 1 else 2), by
    have hb := b.isLt
    split <;> omega⟩

def outcomeCheck {n : ℕ} (c : ComponentForest (Fin (10 * n)))
    (outcome : Option (List ℕ)) : Prop :=
  match outcome with
  | none => ∃ a : Fin (10 * n), ∀ b : Fin (2 * n), c.root a ≠ c.root (finalVertex b)
  | some s =>
    (∀ a : Fin (10 * n), ∃ b : Fin (2 * n), c.root a = c.root (finalVertex b)) ∧
      (∀ a b : Fin (2 * n), c.root (finalVertex a) = c.root (finalVertex b) ↔
        a = b ∨ s.getD a.val 0 = b.val)

instance {n : ℕ} (c : ComponentForest (Fin (10 * n))) (o : Option (List ℕ)) :
    Decidable (outcomeCheck c o) := by
  unfold outcomeCheck
  split <;> infer_instance

def forestFromData {N : ℕ} (d : List ℕ × List ℕ × List ℕ) : ComponentForest (Fin N) :=
  listForest d.1 d.2.1 d.2.2

instance {N : ℕ} (edges : List (ℕ × ℕ)) (c : ComponentForest (Fin N)) :
    Decidable (validListForest edges c) := by
  unfold validListForest
  infer_instance

#print axioms transition_connectivity_iff

end OMA.S_oeis_a400778
