import IndexedConnectivity

/-! Exact final single-loop test on the fixed finite boundary graph. -/

namespace OMA.S_oeis_a400778

def fullRelation {n k : ℕ} (p : Placement n k) (f g : Flag n k) : Prop :=
  alongArc f g ∨ atSide p f g

theorem openConnected_connected {n k : ℕ} (p : Placement n k) {f g : Flag n k}
    (h : openConnected p f g) : connected p f g := by
  exact Relation.EqvGen.mono (fun _ _ h => h.imp_right And.left) _ _ h

def closedBoundaryRelation {n k : ℕ} (p : Placement n (k + 1))
    (a b : CutBoundary n k) : Prop := fullRelation p a.val b.val

theorem fullRelation_expansion {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) {x y : Flag n (k + 1)} (h : fullRelation p x y) :
    A400778Research.expanded (oldRegionRelation p)
      (Subtype.val : CutBoundary n k → Flag n (k + 1)) (closedBoundaryRelation p) x y := by
  by_cases hc : (midpoint x).1 = 2 * (k + 1)
  · rcases h with harc | hside
    · have ho := openRelation_expansion hk p (Or.inl harc)
      rcases ho with ho | ⟨a, b, hab, rfl, rfl⟩
      · exact Or.inl ho
      · exact Or.inr ⟨a, b, hab.imp_right And.left, rfl, rfl⟩
    · have hx : 2 * k ≤ (midpoint x).1 := by omega
      have hy : 2 * k ≤ (midpoint y).1 := by rw [← hside.2.1]; exact hx
      exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, Or.inr hside, rfl, rfl⟩
  · have hopen : openRelation p x y := h.imp_right (fun hs => ⟨hs, hc⟩)
    rcases openRelation_expansion hk p hopen with ho | ⟨a, b, hab, rfl, rfl⟩
    · exact Or.inl ho
    · exact Or.inr ⟨a, b, hab.imp_right And.left, rfl, rfl⟩

theorem connected_expansion_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x y : Flag n (k + 1)) :
    connected p x y ↔
      Relation.EqvGen (A400778Research.expanded (oldRegionRelation p)
        (Subtype.val : CutBoundary n k → Flag n (k + 1)) (closedBoundaryRelation p)) x y := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ h => fullRelation_expansion hk p h) _ _
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨f, g, rfl, rfl, hfg⟩ | ⟨a, b, hab, rfl, rfl⟩
      · exact openConnected_connected p (openConnected_prefix hk p hfg)
      · exact Relation.EqvGen.rel _ _ hab
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

def fullCutRelation {n k : ℕ} (p : Placement n (k + 1))
    (a b : CutBoundary n k) : Prop :=
  oldRegionRelation p a.val b.val ∨ fullRelation p a.val b.val

theorem full_cut_connectivity_reduced {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : CutBoundary n k) :
    connected p a.val b.val ↔ Relation.EqvGen (fullCutRelation p) a b := by
  rw [connected_expansion_iff hk p]
  rw [A400778Research.boundary_connectivity_iff (oldRegion_covers_cut p live)]
  constructor
  · intro h
    induction h with
    | rel a b h =>
      rcases h with hold | hnew
      · rcases (oldRegion_eqvGen_iff p a.val b.val).mp hold with he | hr
        · have he' : a = b := Subtype.ext he
          subst b
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl hr)
      · exact Relation.EqvGen.rel _ _ (Or.inr hnew)
    | refl a => exact Relation.EqvGen.refl _
    | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · apply Relation.EqvGen.mono
    intro a b h
    rcases h with h | h
    · exact Or.inl (Relation.EqvGen.rel _ _ h)
    · exact Or.inr h

def normalizedFullCutRelation {n : ℕ}
    (r : (Fin n × Bool) → (Fin n × Bool) → Prop) (q : Placement n 2)
    (a b : CutIndex n) : Prop :=
  indexedOldRelation r a b ∨
    fullRelation q (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b)

theorem indexed_full_connectivity {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : CutIndex n) :
    connected p (cutFlag hk a) (cutFlag hk b) ↔
      Relation.EqvGen
        (normalizedFullCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a b := by
  have h := full_cut_connectivity_reduced hk p live (cutEquiv hk a) (cutEquiv hk b)
  rw [A400778Research.eqvGen_equiv_iff (cutEquiv hk)] at h
  have hr : (fun x y => fullCutRelation p (cutEquiv hk x) (cutEquiv hk y)) =
      normalizedFullCutRelation (oldBoundaryRelation hk (restrictPlacement p))
        (normalizePlacement p) := by
    funext x y
    apply propext
    simp only [fullCutRelation, cutEquiv_val, normalizedFullCutRelation,
      oldRegion_cutFlag_iff hk, fullRelation, alongArc_cutFlag_iff hk, atSide_cutFlag_iff hk]
  simpa only [cutEquiv_val, hr] using h

theorem singleLoop_iff_indexed {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n (k + 1)) :
    singleLoop p ↔ meetsCut (restrictPlacement p) ∧
      ∀ a b : CutIndex n, Relation.EqvGen
        (normalizedFullCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a b := by
  constructor
  · intro h
    have live := singleLoop_prefix_meetsCut hk p h
    exact ⟨live, fun a b => (indexed_full_connectivity hk p live a b).mp
      (h.2 (cutFlag hk a) (cutFlag hk b))⟩
  · rintro ⟨live, h⟩
    refine ⟨⟨(((⟨0, by omega⟩, ⟨0, by omega⟩), 0), false)⟩, ?_⟩
    intro f g
    obtain ⟨a, hfa⟩ := openConnected_reaches_cut hk p live f
    obtain ⟨b, hgb⟩ := openConnected_reaches_cut hk p live g
    exact Relation.EqvGen.trans _ _ _ (openConnected_connected p hfa)
      (Relation.EqvGen.trans _ _ _ ((indexed_full_connectivity hk p live a b).mpr (h a b))
        (Relation.EqvGen.symm _ _ (openConnected_connected p hgb)))

#print axioms indexed_full_connectivity
#print axioms singleLoop_iff_indexed

end OMA.S_oeis_a400778
