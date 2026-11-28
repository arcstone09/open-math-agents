import ColumnNormalization

/-! Connectivity of a whole geometric extension, expressed on the fixed
finite cut index. This is a uniform theorem in the number of columns. -/

namespace A400778Research

theorem eqvGen_equiv_iff {α β : Type*} (e : α ≃ β) (r : β → β → Prop) (a b : α) :
    Relation.EqvGen r (e a) (e b) ↔
      Relation.EqvGen (fun x y => r (e x) (e y)) a b := by
  have forward : ∀ x y, Relation.EqvGen r x y →
      Relation.EqvGen (fun u v => r (e u) (e v)) (e.symm x) (e.symm y) := by
    intro x y h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ (by simpa using h)
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  constructor
  · intro h
    simpa using forward _ _ h
  · intro h
    induction h with
    | rel x y h => exact Relation.EqvGen.rel _ _ h
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

end A400778Research

namespace OMA.S_oeis_a400778

def indexedOldRelation {n : ℕ} (r : (Fin n × Bool) → (Fin n × Bool) → Prop) :
    CutIndex n → CutIndex n → Prop
  | Sum.inl a, Sum.inl b => r a b
  | _, _ => False

def oldBoundaryRelation {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (a b : Fin n × Bool) : Prop := openConnected p (eastFlag hk a) (eastFlag hk b)

theorem oldRegion_cutFlag_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (a b : CutIndex n) :
    oldRegionRelation p (cutFlag hk a) (cutFlag hk b) ↔
      indexedOldRelation (oldBoundaryRelation hk (restrictPlacement p)) a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      constructor
      · rintro ⟨f, g, hf, hg, h⟩
        have hf' : eastFlag hk a = f := prefixFlag_injective hf
        have hg' : eastFlag hk b = g := prefixFlag_injective hg
        subst f
        subst g
        exact h
      · intro h
        exact ⟨eastFlag hk a, eastFlag hk b, rfl, rfl, h⟩
    | inr b =>
      constructor
      · rintro ⟨f, g, _, hg, _⟩
        exact prefixFlag_ne_lastFlag g b hg.symm
      · exact False.elim
  | inr a =>
    cases b <;> constructor
    all_goals
      first
      | rintro ⟨f, g, hf, _, _⟩; exact prefixFlag_ne_lastFlag f a hf.symm
      | exact False.elim

def normalizedCutRelation {n : ℕ}
    (r : (Fin n × Bool) → (Fin n × Bool) → Prop) (q : Placement n 2)
    (a b : CutIndex n) : Prop :=
  indexedOldRelation r a b ∨
    openRelation q (cutFlag (k := 1) (by decide) a) (cutFlag (k := 1) (by decide) b)

theorem indexed_cut_connectivity {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : CutIndex n) :
    openConnected p (cutFlag hk a) (cutFlag hk b) ↔
      Relation.EqvGen
        (normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a b := by
  have h := cut_connectivity_reduced hk p live (cutEquiv hk a) (cutEquiv hk b)
  rw [A400778Research.eqvGen_equiv_iff (cutEquiv hk)] at h
  have hr : (fun x y => localCutRelation p (cutEquiv hk x) (cutEquiv hk y)) =
      normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
        (normalizePlacement p) := by
    funext x y
    apply propext
    simp only [localCutRelation, cutEquiv_val, normalizedCutRelation,
      oldRegion_cutFlag_iff hk, openRelation_cutFlag_iff hk]
  simpa only [cutEquiv_val, hr] using h

theorem openConnected_reaches_cut {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (f : Flag n (k + 1)) :
    ∃ b : CutIndex n, openConnected p f (cutFlag hk b) := by
  rcases flag_cases f with ⟨g, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨h, hh, hgh⟩ := live g
    refine ⟨Sum.inl (h.1.1.1, !h.2), ?_⟩
    rw [cutFlag, eastFlag_decode hk h hh]
    exact openConnected_prefix hk p hgh
  · exact ⟨Sum.inr g, Relation.EqvGen.refl _⟩

def finalIndex {n : ℕ} (b : Fin n × Bool) : CutIndex n :=
  Sum.inr (eastFlag (k := 1) (by decide) b)

theorem cutFlag_finalIndex {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) :
    cutFlag hk (finalIndex b) = eastFlag (k := k + 1) (by omega) b := by
  simp [cutFlag, finalIndex, eastFlag, lastFlag]

theorem meetsCut_iff_indexed {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p)) :
    meetsCut p ↔ ∀ a : CutIndex n, ∃ b : Fin n × Bool,
      Relation.EqvGen
        (normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) a (finalIndex b) := by
  constructor
  · intro h a
    obtain ⟨g, hg, hag⟩ := h (cutFlag hk a)
    refine ⟨(g.1.1.1, !g.2), (indexed_cut_connectivity hk p live _ _).mp ?_⟩
    rw [cutFlag_finalIndex hk, eastFlag_decode (by omega) g hg]
    exact hag
  · intro h f
    obtain ⟨a, hfa⟩ := openConnected_reaches_cut hk p live f
    obtain ⟨b, hab⟩ := h a
    refine ⟨eastFlag (k := k + 1) (by omega) b, ?_, ?_⟩
    · simp only [midpoint_eastFlag]
    · have hab' := (indexed_cut_connectivity hk p live a (finalIndex b)).mpr hab
      rw [cutFlag_finalIndex hk] at hab'
      exact Relation.EqvGen.trans _ _ _ hfa hab'

theorem new_boundary_relation_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (a b : Fin n × Bool) :
    oldBoundaryRelation (k := k + 1) (by omega) p a b ↔
      Relation.EqvGen
        (normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
          (normalizePlacement p)) (finalIndex a) (finalIndex b) := by
  have h := indexed_cut_connectivity hk p live (finalIndex a) (finalIndex b)
  simpa only [cutFlag_finalIndex, oldBoundaryRelation] using h

#print axioms indexed_cut_connectivity
#print axioms openConnected_reaches_cut
#print axioms meetsCut_iff_indexed
#print axioms new_boundary_relation_iff

end OMA.S_oeis_a400778
