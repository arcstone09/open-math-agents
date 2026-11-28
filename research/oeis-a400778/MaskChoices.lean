import GeometricEncoding
import NewChoices

namespace OMA.S_oeis_a400778

def choicePlacement {n : ℕ} (q : NewChoice n) : Placement n 2 :=
  ⟨q.val, Finset.mem_powerset.mpr (by
    rw [internalSides_step n 1 (by decide)]
    exact Finset.Subset.trans (Finset.mem_powerset.mp q.property) Finset.subset_union_right)⟩

def maskChoice (n mask : ℕ) : NewChoice n :=
  ⟨(stepChoice n mask).val ∩ newSides n 1,
    Finset.mem_powerset.mpr Finset.inter_subset_right⟩

theorem stepChoice_newSides (n mask : ℕ) : (stepChoice n mask).val ⊆ newSides n 1 := by
  intro x hx
  obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hx
  rw [internalSides_step n 1 (by decide)] at hi
  rcases Finset.mem_union.mp hi with hold | hnew
  · have he := internalSides_x_lt hold
    rcases hm with ⟨hx, _⟩ | ⟨hx, _⟩ <;> omega
  · exact hnew

theorem maskChoice_val (n mask : ℕ) : (maskChoice n mask).val = (stepChoice n mask).val := by
  exact Finset.inter_eq_left.mpr (stepChoice_newSides n mask)

theorem normalized_mirror_mask {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (mask : ℕ) (hm : extractNewChoice p = maskChoice n mask) (x : Point) (hx : 2 ≤ x.1) :
    x ∈ (normalizePlacement p).val ↔ x ∈ (stepChoice n mask).val := by
  rw [normalizePlacement_mem_new hk p x hx, hm, maskChoice_val]

theorem openRelation_normalized_mask {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (mask : ℕ) (hm : extractNewChoice p = maskChoice n mask) (a b : CutIndex n) :
    openRelation (normalizePlacement p)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) ↔
      openRelation (stepChoice n mask)
        (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b) := by
  have ha := cutFlag_at_boundary (k := 1) (by decide) a
  simp only [openRelation, atSide, normalized_mirror_mask hk p mask hm _ ha]

#print axioms normalized_mirror_mask
#print axioms openRelation_normalized_mask

end OMA.S_oeis_a400778
