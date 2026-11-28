import TransitionGraphs

namespace OMA.S_oeis_a400778

open A400778Research

def firstEdges (n mask : ℕ) : List (ℕ × ℕ) :=
  initialPairs n none ++ operations n true mask

def firstGraph (n mask : ℕ) (a b : Fin (8 * n)) : Prop :=
  openRelation (firstChoice n mask) ((flagNumberEquiv n).symm a) ((flagNumberEquiv n).symm b)

instance (n mask : ℕ) (a b : Fin (8 * n)) : Decidable (firstGraph n mask a b) := by
  unfold firstGraph openRelation atSide alongArc
  infer_instance

def firstFinalVertex {n : ℕ} (b : Fin (2 * n)) : Fin (8 * n) :=
  ⟨8 * (b.val / 2) + (if b.val % 2 = 0 then 1 else 2), by
    have hb := b.isLt
    split <;> omega⟩

def firstOutcomeCheck {n : ℕ} (c : ComponentForest (Fin (8 * n))) (s : List ℕ) : Prop :=
  (∀ a : Fin (8 * n), ∃ b : Fin (2 * n), c.root a = c.root (firstFinalVertex b)) ∧
    (∀ a b : Fin (2 * n), c.root (firstFinalVertex a) = c.root (firstFinalVertex b) ↔
      a = b ∨ s.getD a.val 0 = b.val)

instance {n : ℕ} (c : ComponentForest (Fin (8 * n))) (s : List ℕ) :
    Decidable (firstOutcomeCheck c s) := by
  unfold firstOutcomeCheck
  infer_instance

theorem first_numeric_connectivity (n mask : ℕ) (a b : Fin (8 * n)) :
    openConnected (firstChoice n mask) ((flagNumberEquiv n).symm a)
        ((flagNumberEquiv n).symm b) ↔ Relation.EqvGen (firstGraph n mask) a b := by
  exact eqvGen_equiv_iff (flagNumberEquiv n).symm _ a b

theorem first_finalVertex_eq {n : ℕ} (b : Fin n × Bool) :
    flagNumberEquiv n (eastFlag (k := 1) (by decide) b) = firstFinalVertex (endNumberEquiv n b) := by
  rcases b with ⟨r, b⟩
  cases b <;> apply Fin.ext <;>
    simp [firstFinalVertex, flagNumberEquiv, endNumberEquiv,
      finProdFinEquiv, boolFinTwo, eastFlag] <;> omega

theorem firstGraph_roots {n mask : ℕ} (c : ComponentForest (Fin (8 * n)))
    (edges : ∀ a b, firstGraph n mask a b ↔ edgeRelation (firstEdges n mask) a b)
    (valid : validListForest (firstEdges n mask) c) (a b : Fin (8 * n)) :
    Relation.EqvGen (firstGraph n mask) a b ↔ c.root a = c.root b := by
  have he : firstGraph n mask = edgeRelation (firstEdges n mask) := by
    funext a b
    exact propext (edges a b)
  rw [he]
  exact c.connected_iff (validListForest_sound _ _ valid) a b

#print axioms first_numeric_connectivity
#print axioms firstGraph_roots

end OMA.S_oeis_a400778
