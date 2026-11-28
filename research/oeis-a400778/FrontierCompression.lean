import Mathlib.Logic.Relation
import Mathlib.Logic.Function.Basic

/-!
Connectivity under elimination of an old region. This is a general lemma for
the mirror frontier argument, not a proof of the mirror counting formulas.
Every old connected component must meet the retained interface. This hypothesis
is precisely what fails when a closed component has been discarded.
-/

namespace A400778Research

variable {α β : Type*}

def expanded (r : α → α → Prop) (i : β → α) (q : β → β → Prop)
    (x y : α) : Prop :=
  r x y ∨ ∃ b c, q b c ∧ x = i b ∧ y = i c

def compressed (r : α → α → Prop) (i : β → α) (q : β → β → Prop)
    (b c : β) : Prop :=
  Relation.EqvGen r (i b) (i c) ∨ q b c

theorem lift_compressed {r : α → α → Prop} {i : β → α} {q : β → β → Prop}
    {b c : β} (h : Relation.EqvGen (compressed r i q) b c) :
    Relation.EqvGen (expanded r i q) (i b) (i c) := by
  induction h with
  | rel b c h =>
    rcases h with h | h
    · exact Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ h
    · exact Relation.EqvGen.rel _ _ (Or.inr ⟨b, c, h, rfl, rfl⟩)
  | refl b => exact Relation.EqvGen.refl _
  | symm b c _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans b c d _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem map_expanded {r : α → α → Prop} {i : β → α} {q : β → β → Prop}
    (f : α → β) (cover : ∀ x, Relation.EqvGen r x (i (f x)))
    {x y : α} (h : Relation.EqvGen (expanded r i q) x y) :
    Relation.EqvGen (compressed r i q) (f x) (f y) := by
  induction h with
  | rel x y h =>
    rcases h with h | ⟨b, c, h, rfl, rfl⟩
    · apply Relation.EqvGen.rel
      apply Or.inl
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (cover x))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ h) (cover y))
    · exact Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.symm _ _ (cover (i b)))))
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h))
          (Relation.EqvGen.rel _ _ (Or.inl (cover (i c)))))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem boundary_connectivity_iff {r : α → α → Prop} {i : β → α}
    {q : β → β → Prop} (cover : ∀ x, ∃ b, Relation.EqvGen r x (i b))
    (b c : β) :
    Relation.EqvGen (expanded r i q) (i b) (i c) ↔
      Relation.EqvGen (compressed r i q) b c := by
  classical
  let f : α → β := fun x => Classical.choose (cover x)
  have hf : ∀ x, Relation.EqvGen r x (i (f x)) := fun x => Classical.choose_spec (cover x)
  constructor
  · intro h
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl (hf (i b))))
      (Relation.EqvGen.trans _ _ _ (map_expanded f hf h)
        (Relation.EqvGen.rel _ _ (Or.inl (Relation.EqvGen.symm _ _ (hf (i c))))))
  · exact lift_compressed

theorem full_connectivity_iff {r : α → α → Prop} {i : β → α}
    {q : β → β → Prop} (cover : ∀ x, ∃ b, Relation.EqvGen r x (i b)) :
    (∀ x y, Relation.EqvGen (expanded r i q) x y) ↔
      (∀ b c, Relation.EqvGen (compressed r i q) b c) := by
  constructor
  · intro h b c
    exact (boundary_connectivity_iff cover b c).mp (h (i b) (i c))
  · intro h x y
    obtain ⟨b, hb⟩ := cover x
    obtain ⟨c, hc⟩ := cover y
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ hb)
      (Relation.EqvGen.trans _ _ _ (lift_compressed (h b c))
        (Relation.EqvGen.symm _ _ (Relation.EqvGen.mono (fun _ _ h => Or.inl h) _ _ hc)))

/-- A component disjoint from the interface can never acquire new connections. -/
theorem sealed_component_persists {r : α → α → Prop} {i : β → α}
    {q : β → β → Prop} (seed : α)
    (sealed : ∀ b, ¬ Relation.EqvGen r seed (i b)) {y : α}
    (h : Relation.EqvGen (expanded r i q) seed y) : Relation.EqvGen r seed y := by
  have invariant : ∀ x y, Relation.EqvGen (expanded r i q) x y →
      (Relation.EqvGen r seed x ↔ Relation.EqvGen r seed y) := by
    intro x y h
    induction h with
    | rel x y h =>
      rcases h with h | ⟨b, c, _, rfl, rfl⟩
      · constructor
        · intro hx
          exact Relation.EqvGen.trans _ _ _ hx (Relation.EqvGen.rel _ _ h)
        · intro hy
          exact Relation.EqvGen.trans _ _ _ hy
            (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
      · exact iff_of_false (sealed b) (sealed c)
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (invariant seed y h).mp (Relation.EqvGen.refl _)

def mergeRelation (r : α → α → Prop) (a b x y : α) : Prop :=
  r x y ∨ (r x a ∧ r b y) ∨ (r x b ∧ r a y)

theorem mergeRelation_equivalence {r : α → α → Prop} (hr : Equivalence r) (a b : α) :
    Equivalence (mergeRelation r a b) := by
  refine ⟨fun x => Or.inl (hr.refl x), ?_, ?_⟩
  · intro x y h
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (hr.symm h)
    · exact Or.inr (Or.inr ⟨hr.symm h₂, hr.symm h₁⟩)
    · exact Or.inr (Or.inl ⟨hr.symm h₂, hr.symm h₁⟩)
  · intro x y z h₁ h₂
    rcases h₁ with h₁ | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
    · rcases h₂ with h₂ | ⟨hya, hbz⟩ | ⟨hyb, haz⟩
      · exact Or.inl (hr.trans h₁ h₂)
      · exact Or.inr (Or.inl ⟨hr.trans h₁ hya, hbz⟩)
      · exact Or.inr (Or.inr ⟨hr.trans h₁ hyb, haz⟩)
    · rcases h₂ with h₂ | ⟨_, hbz⟩ | ⟨_, haz⟩
      · exact Or.inr (Or.inl ⟨hxa, hr.trans hby h₂⟩)
      · exact Or.inr (Or.inl ⟨hxa, hbz⟩)
      · exact Or.inl (hr.trans hxa haz)
    · rcases h₂ with h₂ | ⟨_, hbz⟩ | ⟨_, haz⟩
      · exact Or.inr (Or.inr ⟨hxb, hr.trans hay h₂⟩)
      · exact Or.inl (hr.trans hxb hbz)
      · exact Or.inr (Or.inr ⟨hxb, haz⟩)

/-- Exact connectivity update when a single pair of exposed ends is glued. -/
theorem glue_one_pair {r : α → α → Prop} (hr : Equivalence r) (a b x y : α) :
    Relation.EqvGen (fun x y => r x y ∨ (x = a ∧ y = b)) x y ↔
      mergeRelation r a b x y := by
  have hm := mergeRelation_equivalence hr a b
  constructor
  · intro h
    induction h with
    | rel x y h =>
      rcases h with h | ⟨rfl, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hr.refl _, hr.refl _⟩)
    | refl x => exact hm.refl x
    | symm x y _ ih => exact hm.symm ih
    | trans x y z _ _ ih₁ ih₂ => exact hm.trans ih₁ ih₂
  · intro h
    have old : ∀ x y, r x y →
        Relation.EqvGen (fun x y => r x y ∨ (x = a ∧ y = b)) x y :=
      fun x y h => Relation.EqvGen.rel x y (Or.inl h)
    have bridge : Relation.EqvGen (fun x y => r x y ∨ (x = a ∧ y = b)) a b :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩)
    rcases h with h | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
    · exact old x y h
    · exact Relation.EqvGen.trans _ _ _ (old x a hxa)
        (Relation.EqvGen.trans _ _ _ bridge (old b y hby))
    · exact Relation.EqvGen.trans _ _ _ (old x b hxb)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ bridge) (old a y hay))

def pairRelation (p : α → α) (x y : α) : Prop := x = y ∨ p x = y

theorem pairRelation_equivalence {p : α → α} (hp : Function.Involutive p) :
    Equivalence (pairRelation p) := by
  refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
  · intro x y h
    rcases h with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [← h, hp x])
  · intro x y z h₁ h₂
    rcases h₁ with rfl | h₁
    · exact h₂
    rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inl (by simpa only [← h₁, hp x] using h₂)

def splicePartner [DecidableEq α] (p : α → α) (a b x : α) : α :=
  if x = p a then p b else if x = p b then p a else p x

theorem involution_apply_eq {p : α → α} (hp : Function.Involutive p) (x y : α) :
    p x = y ↔ x = p y := by
  constructor
  · intro h
    exact (hp x).symm.trans (congrArg p h)
  · intro h
    rw [h, hp y]

/-- Removing the two glued ends joins their former partners, with no other
change to the connectivity relation on surviving ends. -/
theorem splice_connectivity [DecidableEq α] {p : α → α}
    (hp : Function.Involutive p) {a b x y : α} (hab : a ≠ b)
    (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    mergeRelation (pairRelation p) a b x y ↔
      pairRelation (splicePartner p a b) x y := by
  have hpapb : p a ≠ p b := fun h => hab (hp.injective h)
  simp only [mergeRelation, pairRelation, hxa, hxb, Ne.symm hya, Ne.symm hyb,
    false_or, involution_apply_eq hp x a, involution_apply_eq hp x b]
  by_cases hxpa : x = p a
  · subst x
    simp [splicePartner, hp a, hpapb, Ne.symm hya]
  · by_cases hxpb : x = p b
    · subst x
      simp [splicePartner, hp b, Ne.symm hpapb, Ne.symm hyb]
    · simp [splicePartner, hxpa, hxpb]

#print axioms boundary_connectivity_iff
#print axioms full_connectivity_iff
#print axioms sealed_component_persists
#print axioms glue_one_pair
#print axioms splice_connectivity

end A400778Research
