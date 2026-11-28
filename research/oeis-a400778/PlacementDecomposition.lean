import OMAStatements.S_oeis_a400778

/-! Exact splitting of labelled mirror placements when a column is appended. -/

namespace OMA.S_oeis_a400778

def interfaceSides (n k : ℕ) : Finset Point :=
  (Finset.range n).image fun r => (2 * k, 2 * r + 1)

def lastColumnSides (n k : ℕ) : Finset Point :=
  (Finset.range (n - 1)).image fun r => (2 * k + 1, 2 * r + 2)

theorem image_product_range_succ {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (k : ℕ) (f : α × ℕ → β) :
    ((s ×ˢ Finset.range (k + 1)).image f) =
      ((s ×ˢ Finset.range k).image f) ∪ (s.image fun a => f (a, k)) := by
  ext x
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab, hx⟩ := Finset.mem_image.mp h
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    have hb' := Finset.mem_range.mp hb
    by_cases hbk : b < k
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr hbk⟩, hx⟩))
    · have he : b = k := by omega
      subst b
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨a, ha, hx⟩))
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨⟨a, b⟩, hab, hx⟩ := Finset.mem_image.mp h
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hb' := Finset.mem_range.mp hb
      exact Finset.mem_image.mpr ⟨(a, b),
        Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩, hx⟩
    · obtain ⟨a, ha, hx⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨(a, k),
        Finset.mem_product.mpr ⟨ha, Finset.mem_range.mpr (by omega)⟩, hx⟩

theorem internalSides_step (n k : ℕ) (hk : 1 ≤ k) :
    internalSides n (k + 1) =
      internalSides n k ∪ (interfaceSides n k ∪ lastColumnSides n k) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [internalSides, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [image_product_range_succ (Finset.range n) t,
    image_product_range_succ (Finset.range (n - 1)) (t + 1)]
  simp [interfaceSides, lastColumnSides, Nat.mul_add,
    Finset.union_assoc, Finset.union_comm, Finset.union_left_comm]

theorem internalSides_x_lt {n k : ℕ} {p : Point} (h : p ∈ internalSides n k) :
    p.1 < 2 * k := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨⟨r, c⟩, hrc, hp⟩ := Finset.mem_image.mp h
    have hc := Finset.mem_range.mp (Finset.mem_product.mp hrc).2
    have hx := congrArg Prod.fst hp
    dsimp at hx
    omega
  · obtain ⟨⟨r, c⟩, hrc, hp⟩ := Finset.mem_image.mp h
    have hc := Finset.mem_range.mp (Finset.mem_product.mp hrc).2
    have hx := congrArg Prod.fst hp
    dsimp at hx
    omega

theorem old_new_disjoint (n k : ℕ) :
    Disjoint (internalSides n k) (interfaceSides n k ∪ lastColumnSides n k) := by
  apply Finset.disjoint_left.mpr
  intro p hp hnew
  have hx := internalSides_x_lt hp
  rcases Finset.mem_union.mp hnew with hi | hl
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi
    have he := congrArg Prod.fst hr
    dsimp at he
    omega
  · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hl
    have he := congrArg Prod.fst hr
    dsimp at he
    omega

theorem interface_last_disjoint (n k : ℕ) :
    Disjoint (interfaceSides n k) (lastColumnSides n k) := by
  apply Finset.disjoint_left.mpr
  intro p hi hl
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hi
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hl
  have he := congrArg Prod.fst (hr.trans hs.symm)
  dsimp at he
  omega

def splitPowerset {α : Type*} [DecidableEq α] (s t : Finset α) (h : Disjoint s t) :
    ↥(s ∪ t).powerset ≃ (↥s.powerset × ↥t.powerset) where
  toFun p := (⟨p.val ∩ s, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
    ⟨p.val ∩ t, Finset.mem_powerset.mpr Finset.inter_subset_right⟩)
  invFun p := ⟨p.1.val ∪ p.2.val, Finset.mem_powerset.mpr
    (Finset.union_subset_union (Finset.mem_powerset.mp p.1.property)
      (Finset.mem_powerset.mp p.2.property))⟩
  left_inv p := by
    apply Subtype.ext
    ext x
    have hp := Finset.mem_powerset.mp p.property
    simp only [Finset.mem_union, Finset.mem_inter]
    have hx := @hp x
    aesop
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> ext x
    · have hp := Finset.mem_powerset.mp p.1.property
      have hq := Finset.mem_powerset.mp p.2.property
      have hd := Finset.disjoint_left.mp h
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hx | hx, hs⟩
        · exact hx
        · exact False.elim (hd hs (hq hx))
      · intro hx
        exact ⟨Or.inl hx, hp hx⟩
    · have hp := Finset.mem_powerset.mp p.1.property
      have hq := Finset.mem_powerset.mp p.2.property
      have hd := Finset.disjoint_left.mp h
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hx | hx, ht⟩
        · exact False.elim (hd (hp hx) ht)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hq hx⟩

def stepPlacementEquiv (n k : ℕ) (hk : 1 ≤ k) :
    Placement n (k + 1) ≃
      Placement n k × (↥(interfaceSides n k).powerset × ↥(lastColumnSides n k).powerset) :=
  (Equiv.cast (by rw [Placement, internalSides_step n k hk])).trans
    ((splitPowerset (internalSides n k) (interfaceSides n k ∪ lastColumnSides n k)
      (old_new_disjoint n k)).trans
      (Equiv.prodCongr (Equiv.refl _) (splitPowerset _ _ (interface_last_disjoint n k))))

#print axioms internalSides_step
#print axioms stepPlacementEquiv

end OMA.S_oeis_a400778
