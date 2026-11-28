import BoundaryIndex

/-! The literal graph on a cut is a translate of one fixed two-column graph.
Only the old boundary connectivity and the newly chosen mirrors are needed. -/

namespace OMA.S_oeis_a400778

def shiftPoint (k : ℕ) (x : Point) : Point := (x.1 + 2 * (k - 1), x.2)

theorem shiftPoint_injective (k : ℕ) : Function.Injective (shiftPoint k) := by
  intro x y h
  apply Prod.ext
  · have he := congrArg Prod.fst h
    dsimp [shiftPoint] at he
    omega
  · simpa only [shiftPoint] using congrArg (fun z : Point => z.2) h

theorem midpoint_cutFlag_shift {n k : ℕ} (hk : 1 ≤ k) (b : CutIndex n) :
    midpoint (cutFlag hk b) = shiftPoint k (midpoint (cutFlag (k := 1) (by decide) b)) := by
  cases b with
  | inl b =>
    simp only [cutFlag, midpoint_prefixFlag, midpoint_eastFlag, shiftPoint]
    apply Prod.ext <;> dsimp <;> omega
  | inr f =>
    simp only [cutFlag, midpoint_lastFlag, shiftPoint]
    apply Prod.ext <;> dsimp <;> omega

theorem newSides_shift (n k : ℕ) (hk : 1 ≤ k) (x : Point) :
    shiftPoint k x ∈ interfaceSides n k ∪ lastColumnSides n k ↔
      x ∈ interfaceSides n 1 ∪ lastColumnSides n 1 := by
  simp only [Finset.mem_union, interfaceSides, lastColumnSides, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro (⟨r, hr, he⟩ | ⟨r, hr, he⟩)
    · left
      refine ⟨r, hr, ?_⟩
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      dsimp [shiftPoint] at hx hy
      apply Prod.ext <;> dsimp <;> omega
    · right
      refine ⟨r, hr, ?_⟩
      have hx := congrArg Prod.fst he
      have hy := congrArg Prod.snd he
      dsimp [shiftPoint] at hx hy
      apply Prod.ext <;> dsimp <;> omega
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · left
      refine ⟨r, hr, ?_⟩
      apply Prod.ext <;> dsimp [shiftPoint] <;> omega
    · right
      refine ⟨r, hr, ?_⟩
      apply Prod.ext <;> dsimp [shiftPoint] <;> omega

theorem internalSides_shift_at_cut (n k : ℕ) (hk : 1 ≤ k) (x : Point)
    (hx : 2 ≤ x.1) :
    shiftPoint k x ∈ internalSides n (k + 1) ↔ x ∈ internalSides n 2 := by
  have hleft : shiftPoint k x ∉ internalSides n k := by
    intro h
    have he := internalSides_x_lt h
    dsimp [shiftPoint] at he
    omega
  have hright : x ∉ internalSides n 1 := by
    intro h
    have he := internalSides_x_lt h
    omega
  rw [internalSides_step n k hk, internalSides_step n 1 (by decide)]
  simp only [Finset.mem_union, hleft, hright, false_or]
  simpa only [Finset.mem_union] using newSides_shift n k hk x

def normalizePlacement {n k : ℕ} (p : Placement n (k + 1)) : Placement n 2 :=
  ⟨(internalSides n 2).filter (fun x => shiftPoint k x ∈ p.val),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem normalizePlacement_mem {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x : Point) (hx : 2 ≤ x.1) :
    x ∈ (normalizePlacement p).val ↔ shiftPoint k x ∈ p.val := by
  change x ∈ (internalSides n 2).filter _ ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro h
    exact ⟨(internalSides_shift_at_cut n k hk x hx).mp
      (Finset.mem_powerset.mp p.property h), h⟩

theorem cutFlag_cell_iff {n k : ℕ} (hk : 1 ≤ k) (a b : CutIndex n) :
    (cutFlag hk a).1.1 = (cutFlag hk b).1.1 ↔
      (cutFlag (k := 1) (by decide) a).1.1 = (cutFlag (k := 1) (by decide) b).1.1 := by
  have hne : k - 1 ≠ k := by omega
  have hne' : k ≠ k - 1 := Ne.symm hne
  cases a <;> cases b <;>
    simp [cutFlag, prefixFlag, eastFlag, lastFlag, Prod.ext_iff, Fin.ext_iff, hne, hne']

theorem cutFlag_arc {n k : ℕ} (hk : 1 ≤ k) (a : CutIndex n) :
    (cutFlag hk a).1.2 = (cutFlag (k := 1) (by decide) a).1.2 := by
  cases a <;> rfl

theorem cutFlag_end {n k : ℕ} (hk : 1 ≤ k) (a : CutIndex n) :
    (cutFlag hk a).2 = (cutFlag (k := 1) (by decide) a).2 := by
  cases a <;> rfl

theorem alongArc_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k) (a b : CutIndex n) :
    alongArc (cutFlag hk a) (cutFlag hk b) ↔
      alongArc (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  simp only [alongArc, Prod.ext_iff, cutFlag_cell_iff hk, cutFlag_arc hk, cutFlag_end hk]

theorem atSide_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (a b : CutIndex n) :
    atSide p (cutFlag hk a) (cutFlag hk b) ↔
      atSide (normalizePlacement p)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  have ha := cutFlag_at_boundary (k := 1) (by decide) a
  have hne : cutFlag hk a ≠ cutFlag hk b ↔
      cutFlag (k := 1) (by decide) a ≠ cutFlag (k := 1) (by decide) b := by
    rw [(cutFlag_injective hk).ne_iff, (cutFlag_injective (k := 1) (by decide)).ne_iff]
  have hcell_ne := not_congr (cutFlag_cell_iff hk a b)
  simp only [atSide, hne, midpoint_cutFlag_shift hk,
    (shiftPoint_injective k).eq_iff,
    internalSides_shift_at_cut n k hk _ ha, ← normalizePlacement_mem hk p _ ha,
    cutFlag_cell_iff hk, hcell_ne, cutFlag_arc hk]

theorem openRelation_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (a b : CutIndex n) :
    openRelation p (cutFlag hk a) (cutFlag hk b) ↔
      openRelation (normalizePlacement p)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  have hcut : (midpoint (cutFlag hk a)).1 ≠ 2 * (k + 1) ↔
      (midpoint (cutFlag (k := 1) (by decide) a)).1 ≠ 2 * 2 := by
    rw [midpoint_cutFlag_shift hk]
    dsimp [shiftPoint]
    omega
  simp only [openRelation, alongArc_cutFlag_iff hk, atSide_cutFlag_iff hk, hcut]

#print axioms internalSides_shift_at_cut
#print axioms atSide_cutFlag_iff
#print axioms openRelation_cutFlag_iff

end OMA.S_oeis_a400778
