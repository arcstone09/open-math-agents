import FullBoundary
import ColumnAlgorithm
import GraphCertificates

/-! Computable numeric coordinates for the fixed literal cut graph. -/

namespace OMA.S_oeis_a400778

def boolFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val == 1
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def endNumberEquiv (n : ℕ) : (Fin n × Bool) ≃ Fin (2 * n) :=
  ((Equiv.prodCongr (Equiv.refl _) boolFinTwo).trans finProdFinEquiv).trans
    (finCongr (by omega))

def flagNumberEquiv (n : ℕ) : Flag n 1 ≃ Fin (8 * n) :=
  ((Equiv.prodCongr
    ((Equiv.prodCongr (Equiv.prodUnique (Fin n) (Fin 1)) (Equiv.refl (Fin 4))).trans
      finProdFinEquiv) boolFinTwo).trans finProdFinEquiv).trans
        (finCongr (by omega))

def cutNumberEquiv (n : ℕ) : CutIndex n ≃ Fin (10 * n) :=
  ((Equiv.sumCongr (endNumberEquiv n) (flagNumberEquiv n)).trans finSumFinEquiv).trans
    (finCongr (by omega))

def numericCutFlag (n : ℕ) (a : Fin (10 * n)) : Flag n 2 :=
  cutFlag (k := 1) (by decide) ((cutNumberEquiv n).symm a)

/-- The mask records the n old/new interfaces, followed by the n-1 vertical
sides inside the new column. It places no mirrors in the discarded old interior. -/
def stepChoice (n mask : ℕ) : Placement n 2 :=
  ⟨(internalSides n 2).filter (fun p =>
      (p.1 = 2 ∧ mask.testBit (p.2 / 2)) ∨
      (p.1 = 3 ∧ mask.testBit (n + (p.2 / 2 - 1)))),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def firstChoice (n mask : ℕ) : Placement n 1 :=
  ⟨(internalSides n 1).filter (fun p => mask.testBit (p.2 / 2 - 1)),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def primitiveEdges (n mask : ℕ) : List (ℕ × ℕ) :=
  A400778Research.initialPairs n (some []) ++ A400778Research.operations n false mask

def primitiveGraph (n mask : ℕ) (a b : Fin (10 * n)) : Prop :=
  openRelation (stepChoice n mask) (numericCutFlag n a) (numericCutFlag n b)

instance (n mask : ℕ) (a b : Fin (10 * n)) : Decidable (primitiveGraph n mask a b) := by
  unfold primitiveGraph openRelation atSide alongArc
  infer_instance

theorem endNumberEquiv_val {n : ℕ} (b : Fin n × Bool) :
    (endNumberEquiv n b).val = 2 * b.1.val + if b.2 then 1 else 0 := by
  cases b with
  | mk r b => cases b <;> simp [endNumberEquiv, boolFinTwo, finProdFinEquiv] <;> omega

theorem flagNumberEquiv_val {n : ℕ} (f : Flag n 1) :
    (flagNumberEquiv n f).val = 8 * f.1.1.1.val + 2 * f.1.2.val + if f.2 then 1 else 0 := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  cases e <;> simp [flagNumberEquiv, boolFinTwo, finProdFinEquiv] <;> omega

#print axioms cutNumberEquiv
#print axioms endNumberEquiv_val
#print axioms flagNumberEquiv_val

end OMA.S_oeis_a400778
