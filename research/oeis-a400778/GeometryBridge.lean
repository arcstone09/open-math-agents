import OMAStatements.S_oeis_a400778

/-!
Removing the two endpoint copies of each literal geometric arc preserves
connectivity, uniformly for every rectangle and every mirror placement.
The statement module's unproved main theorem is not used.
-/

namespace OMA.S_oeis_a400778

def arcRelation {n k : ℕ} (p : Placement n k) (a b : Arc n k) : Prop :=
  ∃ e f : Bool, atSide p (a, e) (b, f)

theorem connected_to_canonical {n k : ℕ} (p : Placement n k) (f : Flag n k) :
    connected p f (f.1, false) := by
  rcases f with ⟨a, e⟩
  cases e with
  | false => exact Relation.EqvGen.refl _
  | true => exact Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, by simp⟩)

theorem connected_project {n k : ℕ} {p : Placement n k} {f g : Flag n k}
    (h : connected p f g) : Relation.EqvGen (arcRelation p) f.1 g.1 := by
  induction h with
  | rel f g h =>
    rcases h with ⟨h, _⟩ | h
    · rw [h]
      exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ ⟨f.2, g.2, h⟩
  | refl f => exact Relation.EqvGen.refl _
  | symm f g _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans f g h _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem connected_lift {n k : ℕ} {p : Placement n k} {a b : Arc n k}
    (h : Relation.EqvGen (arcRelation p) a b) :
    connected p (a, false) (b, false) := by
  induction h with
  | rel a b h =>
    obtain ⟨e, f, h⟩ := h
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (connected_to_canonical p (a, e)))
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr h))
        (connected_to_canonical p (b, f)))
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem connected_iff_arc_connected {n k : ℕ} (p : Placement n k) (f g : Flag n k) :
    connected p f g ↔ Relation.EqvGen (arcRelation p) f.1 g.1 := by
  constructor
  · exact connected_project
  · intro h
    exact Relation.EqvGen.trans _ _ _ (connected_to_canonical p f)
      (Relation.EqvGen.trans _ _ _ (connected_lift h)
        (Relation.EqvGen.symm _ _ (connected_to_canonical p g)))

theorem singleLoop_iff_arc_connected {n k : ℕ} (p : Placement n k) :
    singleLoop p ↔ Nonempty (Arc n k) ∧
      ∀ a b : Arc n k, Relation.EqvGen (arcRelation p) a b := by
  constructor
  · rintro ⟨⟨f⟩, h⟩
    exact ⟨⟨f.1⟩, fun a b => connected_project (h (a, false) (b, false))⟩
  · rintro ⟨⟨a⟩, h⟩
    exact ⟨⟨(a, false)⟩, fun f g => (connected_iff_arc_connected p f g).mpr (h f.1 g.1)⟩

theorem internalSides_card (n k : ℕ) :
    (internalSides n k).card = n * (k - 1) + (n - 1) * k := by
  have hv : Function.Injective (fun rc : ℕ × ℕ => (2 * rc.2 + 2, 2 * rc.1 + 1)) := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega
  have hh : Function.Injective (fun rc : ℕ × ℕ => (2 * rc.2 + 1, 2 * rc.1 + 2)) := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> dsimp at * <;> omega
  have hd : Disjoint
      ((Finset.range n ×ˢ Finset.range (k - 1)).image
        fun rc => (2 * rc.2 + 2, 2 * rc.1 + 1))
      ((Finset.range (n - 1) ×ˢ Finset.range k).image
        fun rc => (2 * rc.2 + 1, 2 * rc.1 + 2)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hy
    have h := congrArg Prod.fst (ha.trans hb.symm)
    dsimp at h
    omega
  rw [internalSides, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hv, Finset.card_image_of_injective _ hh]
  simp

theorem placement_card (n k : ℕ) :
    Fintype.card (Placement n k) = 2 ^ (n * (k - 1) + (n - 1) * k) := by
  rw [Fintype.card_coe, Finset.card_powerset, internalSides_card]

theorem a001353_monotone_step (k : ℕ) : a001353 k ≤ a001353 (k + 1) := by
  induction k with
  | zero => simp [a001353]
  | succ k ih =>
    change a001353 (k + 1) ≤ 4 * a001353 (k + 1) - a001353 k
    omega

theorem a001353_recurrence_add (k : ℕ) :
    a001353 (k + 2) + a001353 k = 4 * a001353 (k + 1) := by
  change 4 * a001353 (k + 1) - a001353 k + a001353 k = 4 * a001353 (k + 1)
  have h := a001353_monotone_step k
  omega

def scaledA001353 (k : ℕ) : ℤ := 4 ^ k * (a001353 (k + 1) : ℤ)

theorem scaledA001353_recurrence (k : ℕ) :
    scaledA001353 (k + 2) + 16 * scaledA001353 k =
      16 * scaledA001353 (k + 1) := by
  have h : (a001353 (k + 3) : ℤ) + (a001353 (k + 1) : ℤ) =
      4 * (a001353 (k + 2) : ℤ) := by
    exact_mod_cast a001353_recurrence_add (k + 1)
  unfold scaledA001353
  simp only [pow_add, Nat.add_assoc]
  linear_combination (16 * (4 : ℤ) ^ k) * h

theorem scaledA001353_unique (f : ℕ → ℤ) (h₀ : f 0 = 1) (h₁ : f 1 = 16)
    (recurrence : ∀ k, f (k + 2) + 16 * f k = 16 * f (k + 1)) :
    ∀ k, f k = scaledA001353 k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa [scaledA001353, a001353] using h₀
  | one => simpa [scaledA001353, a001353] using h₁
  | more k hk hk₁ =>
    have h := recurrence k
    have g := scaledA001353_recurrence k
    rw [hk, hk₁] at h
    omega

#print axioms connected_iff_arc_connected
#print axioms singleLoop_iff_arc_connected
#print axioms internalSides_card
#print axioms placement_card
#print axioms scaledA001353_unique

end OMA.S_oeis_a400778
