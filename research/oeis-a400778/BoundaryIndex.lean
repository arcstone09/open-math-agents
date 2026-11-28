import OpenBoundary

/-! A length-independent index for the actual geometric cut.  The left summand
is the two east endpoints per old row, and the right summand is the new column.
No counting formula or transition recurrence is used here. -/

namespace OMA.S_oeis_a400778

def eastFlag {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) : Flag n k :=
  (((b.1, ⟨k - 1, by omega⟩), if b.2 then 1 else 0), !b.2)

theorem midpoint_eastFlag {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) :
    midpoint (eastFlag hk b) = (2 * k, 2 * b.1.val + 1) := by
  rcases b with ⟨r, b⟩
  cases b <;> simp [eastFlag, midpoint, side] <;> omega

theorem at_cut_iff {n k : ℕ} (f : Flag n k) :
    (midpoint f).1 = 2 * k ↔ f.1.1.2.val + 1 = k ∧ side f = 1 := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  have hc := c.isLt
  fin_cases a <;> cases e <;> simp [midpoint, side] <;> omega

theorem eastFlag_decode {n k : ℕ} (hk : 1 ≤ k) (f : Flag n k)
    (hf : (midpoint f).1 = 2 * k) :
    eastFlag hk (f.1.1.1, !f.2) = f := by
  obtain ⟨hc, hs⟩ := (at_cut_iff f).mp hf
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  change c.val + 1 = k at hc
  fin_cases a <;> cases e <;>
    simp [side] at hs <;>
    simp [eastFlag, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem eastFlag_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (eastFlag (n := n) hk) := by
  intro a b h
  apply Prod.ext
  · exact congrArg (fun f : Flag n k => f.1.1.1) h
  · have he := congrArg (fun f : Flag n k => f.2) h
    simpa [eastFlag] using he

abbrev CutIndex (n : ℕ) := (Fin n × Bool) ⊕ Flag n 1

def cutFlag {n k : ℕ} (hk : 1 ≤ k) : CutIndex n → Flag n (k + 1)
  | Sum.inl b => prefixFlag (eastFlag hk b)
  | Sum.inr f => lastFlag f

theorem cutFlag_at_boundary {n k : ℕ} (hk : 1 ≤ k) (b : CutIndex n) :
    2 * k ≤ (midpoint (cutFlag hk b)).1 := by
  cases b with
  | inl b => simp [cutFlag, midpoint_prefixFlag, midpoint_eastFlag]
  | inr f =>
    rw [cutFlag, midpoint_lastFlag]
    dsimp
    omega

theorem lastFlag_injective {n k : ℕ} :
    Function.Injective (@lastFlag n k) := by
  intro f g h
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  rcases g with ⟨⟨⟨s, d⟩, b⟩, t⟩
  fin_cases c
  fin_cases d
  simpa [lastFlag, Prod.ext_iff] using h

theorem prefixFlag_ne_lastFlag {n k : ℕ} (f : Flag n k) (g : Flag n 1) :
    prefixFlag f ≠ lastFlag (k := k) g := by
  intro h
  have he := congrArg (fun f : Flag n (k + 1) => f.1.1.2.val) h
  have hc := f.1.1.2.isLt
  change f.1.1.2.val = k at he
  omega

theorem cutFlag_injective {n k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (cutFlag (n := n) hk) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      exact congrArg Sum.inl (eastFlag_injective hk (prefixFlag_injective h))
    | inr b => exact False.elim (prefixFlag_ne_lastFlag _ _ h)
  | inr a =>
    cases b with
    | inl b => exact False.elim (prefixFlag_ne_lastFlag _ _ h.symm)
    | inr b => exact congrArg Sum.inr (lastFlag_injective h)

theorem cutFlag_surjective {n k : ℕ} (hk : 1 ≤ k) (f : CutBoundary n k) :
    ∃ b : CutIndex n, cutFlag hk b = f.val := by
  rcases flag_cases f.val with ⟨g, hg⟩ | ⟨g, hg⟩
  · have hc : (midpoint g).1 = 2 * k := by
      have hlow := f.property
      rw [hg, midpoint_prefixFlag] at hlow
      have hupp := midpoint_x_le g
      omega
    refine ⟨Sum.inl (g.1.1.1, !g.2), ?_⟩
    rw [cutFlag, eastFlag_decode hk g hc, hg]
  · exact ⟨Sum.inr g, hg.symm⟩

noncomputable def cutEquiv {n k : ℕ} (hk : 1 ≤ k) : CutIndex n ≃ CutBoundary n k :=
  Equiv.ofBijective (fun b => ⟨cutFlag hk b, cutFlag_at_boundary hk b⟩)
    ⟨fun _ _ h => cutFlag_injective hk (congrArg Subtype.val h), fun f => by
      obtain ⟨b, hb⟩ := cutFlag_surjective hk f
      exact ⟨b, Subtype.ext hb⟩⟩

@[simp] theorem cutEquiv_val {n k : ℕ} (hk : 1 ≤ k) (b : CutIndex n) :
    (cutEquiv hk b).val = cutFlag hk b := rfl

#print axioms eastFlag_decode
#print axioms cutEquiv

end OMA.S_oeis_a400778
