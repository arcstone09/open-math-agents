import Mathlib.Logic.Relation
import Mathlib.Tactic

/-! Kernel-checkable finite graph connectivity certificates.  A certificate
contains a component representative and a decreasing-rank forest.  Both
directions of the connectivity claim are proved, not assumed. -/

namespace A400778Research

structure ComponentForest (α : Type*) where
  root : α → α
  parent : α → α
  rank : α → ℕ

def ComponentForest.Valid {α : Type*} (c : ComponentForest α) (r : α → α → Prop) : Prop :=
  (∀ a b, r a b → c.root a = c.root b) ∧
    ∀ a, a = c.root a ∨
      ((r a (c.parent a) ∨ r (c.parent a) a) ∧
        c.root (c.parent a) = c.root a ∧ c.rank (c.parent a) < c.rank a)

theorem ComponentForest.connected_root {α : Type*} (c : ComponentForest α)
    {r : α → α → Prop} (valid : c.Valid r) (a : α) :
    Relation.EqvGen r a (c.root a) := by
  have aux : ∀ m, ∀ a : α, c.rank a = m → Relation.EqvGen r a (c.root a) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha
      rcases valid.2 a with hroot | ⟨hedge, hp, hrank⟩
      · rw [← hroot]
        exact Relation.EqvGen.refl _
      · have step : Relation.EqvGen r a (c.parent a) := by
          rcases hedge with h | h
          · exact Relation.EqvGen.rel _ _ h
          · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)
        have rest := ih (c.rank (c.parent a)) (by omega) (c.parent a) rfl
        rw [hp] at rest
        exact Relation.EqvGen.trans _ _ _ step rest
  exact aux (c.rank a) a rfl

theorem ComponentForest.connected_iff {α : Type*} (c : ComponentForest α)
    {r : α → α → Prop} (valid : c.Valid r) (a b : α) :
    Relation.EqvGen r a b ↔ c.root a = c.root b := by
  constructor
  · intro h
    induction h with
    | rel a b h => exact valid.1 a b h
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b d _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    have ha := c.connected_root valid a
    have hb := c.connected_root valid b
    rw [← h] at hb
    exact Relation.EqvGen.trans _ _ _ ha (Relation.EqvGen.symm _ _ hb)

def edgeRelation {N : ℕ} (edges : List (ℕ × ℕ)) (a b : Fin N) : Prop :=
  (a.val, b.val) ∈ edges ∨ (b.val, a.val) ∈ edges

instance {N : ℕ} (edges : List (ℕ × ℕ)) (a b : Fin N) :
    Decidable (edgeRelation edges a b) := inferInstanceAs (Decidable (_ ∨ _))

def finLookup {N : ℕ} (xs : List ℕ) (a : Fin N) : Fin N :=
  ⟨xs.getD a.val a.val % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

def listForest {N : ℕ} (roots parents ranks : List ℕ) : ComponentForest (Fin N) :=
  ⟨finLookup roots, finLookup parents, fun a => ranks.getD a.val 0⟩

/-- The first conjunct checks edges once each, rather than every ordered pair
of vertices. Modulo indexing is safe even for a malformed input certificate:
the theorem only concludes connectivity when all checks succeed. -/
def validListForest {N : ℕ} (edges : List (ℕ × ℕ)) (c : ComponentForest (Fin N)) : Prop :=
  (∀ ab ∈ edges, ∀ (ha : ab.1 < N) (hb : ab.2 < N),
    c.root ⟨ab.1, ha⟩ = c.root ⟨ab.2, hb⟩) ∧
  ∀ a, a = c.root a ∨
    (edgeRelation edges a (c.parent a) ∧
      c.root (c.parent a) = c.root a ∧ c.rank (c.parent a) < c.rank a)

theorem validListForest_sound {N : ℕ} (edges : List (ℕ × ℕ))
    (c : ComponentForest (Fin N)) (valid : validListForest edges c) :
    c.Valid (edgeRelation edges) := by
  constructor
  · intro a b h
    rcases h with h | h
    · exact valid.1 (a.val, b.val) h a.isLt b.isLt
    · exact (valid.1 (b.val, a.val) h b.isLt a.isLt).symm
  · intro a
    rcases valid.2 a with h | ⟨he, hp, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl he, hp, hr⟩

#print axioms ComponentForest.connected_iff
#print axioms validListForest_sound

end A400778Research
