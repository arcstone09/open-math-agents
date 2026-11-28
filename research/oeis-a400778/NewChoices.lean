import ColumnNormalization

/-! A fixed finite choice type for the mirrors added at each column. -/

namespace OMA.S_oeis_a400778

def newSides (n k : ℕ) : Finset Point := interfaceSides n k ∪ lastColumnSides n k
abbrev NewChoice (n : ℕ) := ↥(newSides n 1).powerset

theorem newSides_image (n k : ℕ) (hk : 1 ≤ k) :
    (newSides n 1).image (shiftPoint k) = newSides n k := by
  unfold newSides interfaceSides lastColumnSides
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1 <;> congr 1 <;> funext r <;>
    apply Prod.ext <;> dsimp [shiftPoint, Function.comp_def] <;> omega

def extractNewChoice {n k : ℕ} (p : Placement n (k + 1)) : NewChoice n :=
  ⟨(newSides n 1).filter (fun x => shiftPoint k x ∈ p.val),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

def shiftChoice {n : ℕ} (k : ℕ) (q : NewChoice n) : Finset Point :=
  q.val.image (shiftPoint k)

theorem shiftChoice_subset {n k : ℕ} (hk : 1 ≤ k) (q : NewChoice n) :
    shiftChoice k q ⊆ newSides n k := by
  rw [← newSides_image n k hk]
  exact Finset.image_subset_image (Finset.mem_powerset.mp q.property)

def appendChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (q : NewChoice n) :
    Placement n (k + 1) :=
  ⟨p.val ∪ shiftChoice k q, Finset.mem_powerset.mpr (by
    rw [internalSides_step n k hk]
    exact Finset.union_subset_union (Finset.mem_powerset.mp p.property) (shiftChoice_subset hk q))⟩

theorem restrict_appendChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (q : NewChoice n) :
    restrictPlacement (appendChoice hk p q) = p := by
  apply Subtype.ext
  ext x
  change x ∈ (p.val ∪ shiftChoice k q) ∩ internalSides n k ↔ x ∈ p.val
  rw [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨hp | hq, hx⟩
    · exact hp
    · exact False.elim (Finset.disjoint_left.mp (old_new_disjoint n k) hx
        (shiftChoice_subset hk q hq))
  · intro hp
    exact ⟨Or.inl hp, Finset.mem_powerset.mp p.property hp⟩

theorem extract_appendChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (q : NewChoice n) :
    extractNewChoice (appendChoice hk p q) = q := by
  apply Subtype.ext
  ext x
  change x ∈ (newSides n 1).filter _ ↔ x ∈ q.val
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hm⟩
    change shiftPoint k x ∈ p.val ∪ shiftChoice k q at hm
    rcases Finset.mem_union.mp hm with hp | hq
    · have hn := (newSides_shift n k hk x).mpr hx
      exact False.elim (Finset.disjoint_left.mp (old_new_disjoint n k)
        (Finset.mem_powerset.mp p.property hp) hn)
    · obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hq
      have he' := shiftPoint_injective k he
      rwa [he'] at hy
  · intro hx
    refine ⟨Finset.mem_powerset.mp q.property hx, ?_⟩
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨x, hx, rfl⟩))

theorem append_extractChoice {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1)) :
    appendChoice hk (restrictPlacement p) (extractNewChoice p) = p := by
  apply Subtype.ext
  ext x
  change x ∈ (p.val ∩ internalSides n k) ∪ shiftChoice k (extractNewChoice p) ↔ x ∈ p.val
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_inter.mp h).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hy).2
  · intro h
    have hx := Finset.mem_powerset.mp p.property h
    rw [internalSides_step n k hk] at hx
    rcases Finset.mem_union.mp hx with hold | hnew
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨h, hold⟩))
    · have hi : x ∈ (newSides n 1).image (shiftPoint k) := by
        rw [newSides_image n k hk]
        exact hnew
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
        ⟨y, Finset.mem_filter.mpr ⟨hy, h⟩, rfl⟩))

def normalizedPlacementEquiv (n k : ℕ) (hk : 1 ≤ k) :
    Placement n (k + 1) ≃ Placement n k × NewChoice n where
  toFun p := (restrictPlacement p, extractNewChoice p)
  invFun pq := appendChoice hk pq.1 pq.2
  left_inv p := append_extractChoice hk p
  right_inv pq := Prod.ext (restrict_appendChoice hk pq.1 pq.2) (extract_appendChoice hk pq.1 pq.2)

/-- The normalized mirrors at every side used by the retained graph are exactly
the new choice, regardless of the mirrors in the old interior. -/
theorem normalizePlacement_mem_new {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (x : Point) (hx : 2 ≤ x.1) :
    x ∈ (normalizePlacement p).val ↔ x ∈ (extractNewChoice p).val := by
  rw [normalizePlacement_mem hk p x hx]
  change shiftPoint k x ∈ p.val ↔ x ∈ (newSides n 1).filter _
  rw [Finset.mem_filter]
  constructor
  · intro h
    have hi := (internalSides_shift_at_cut n k hk x hx).mp (Finset.mem_powerset.mp p.property h)
    rw [internalSides_step n 1 (by decide)] at hi
    rcases Finset.mem_union.mp hi with hold | hnew
    · have he := internalSides_x_lt hold
      omega
    · exact ⟨hnew, h⟩
  · exact And.right

#print axioms normalizedPlacementEquiv
#print axioms normalizePlacement_mem_new

end OMA.S_oeis_a400778
