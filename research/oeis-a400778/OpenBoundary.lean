import PlacementDecomposition
import FrontierCompression

/-! Restriction and embedding of the literal geometry across a vertical cut. -/

namespace OMA.S_oeis_a400778

def prefixFlag {n k : ℕ} (f : Flag n k) : Flag n (k + 1) :=
  (((f.1.1.1, f.1.1.2.castSucc), f.1.2), f.2)

theorem prefixFlag_injective {n k : ℕ} :
    Function.Injective (@prefixFlag n k) := by
  intro f g h
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · exact congrArg (fun x : Flag n (k + 1) => x.1.1.1) h
      · apply Fin.ext
        exact congrArg (fun x : Flag n (k + 1) => x.1.1.2.val) h
    · exact congrArg (fun x : Flag n (k + 1) => x.1.2) h
  · exact congrArg (fun x : Flag n (k + 1) => x.2) h

theorem midpoint_prefixFlag {n k : ℕ} (f : Flag n k) :
    midpoint (prefixFlag f) = midpoint f := rfl

theorem midpoint_x_le {n k : ℕ} (f : Flag n k) : (midpoint f).1 ≤ 2 * k := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  have hc := c.isLt
  fin_cases a <;> cases e <;> simp [midpoint, side] <;> omega

theorem internalSides_below_cut (n k : ℕ) (hk : 1 ≤ k) (p : Point)
    (hp : p.1 < 2 * k) :
    p ∈ internalSides n (k + 1) ↔ p ∈ internalSides n k := by
  rw [internalSides_step n k hk]
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact h
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
        have he := congrArg Prod.fst hr
        dsimp at he
        omega
      · obtain ⟨r, _, hr⟩ := Finset.mem_image.mp h
        have he := congrArg Prod.fst hr
        dsimp at he
        omega
  · exact fun h => Finset.mem_union.mpr (Or.inl h)

def restrictPlacement {n k : ℕ} (p : Placement n (k + 1)) : Placement n k :=
  ⟨p.val ∩ internalSides n k, Finset.mem_powerset.mpr Finset.inter_subset_right⟩

theorem restrictPlacement_mem {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x : Point) (hx : x.1 < 2 * k) :
    x ∈ (restrictPlacement p).val ↔ x ∈ p.val := by
  change x ∈ p.val ∩ internalSides n k ↔ x ∈ p.val
  rw [Finset.mem_inter]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, (internalSides_below_cut n k hk x hx).mp
      (Finset.mem_powerset.mp p.property h)⟩

theorem atSide_prefix_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (f g : Flag n k)
    (hf : (midpoint f).1 < 2 * k) :
    atSide p (prefixFlag f) (prefixFlag g) ↔ atSide (restrictPlacement p) f g := by
  have hne : prefixFlag f ≠ prefixFlag g ↔ f ≠ g := prefixFlag_injective.ne_iff
  have hcell : (prefixFlag f).1.1 = (prefixFlag g).1.1 ↔ f.1.1 = g.1.1 := by
    simp only [prefixFlag, Prod.ext_iff, Fin.castSucc_inj]
  have hcell_ne : (prefixFlag f).1.1 ≠ (prefixFlag g).1.1 ↔ f.1.1 ≠ g.1.1 :=
    not_congr hcell
  simp only [atSide, hne, midpoint_prefixFlag, internalSides_below_cut n k hk _ hf,
    restrictPlacement_mem hk p _ hf, hcell, hcell_ne]
  rfl

def lastFlag {n k : ℕ} (f : Flag n 1) : Flag n (k + 1) :=
  (((f.1.1.1, ⟨k, Nat.lt_succ_self k⟩), f.1.2), f.2)

theorem midpoint_lastFlag {n k : ℕ} (f : Flag n 1) :
    midpoint (lastFlag (k := k) f) = ((midpoint f).1 + 2 * k, (midpoint f).2) := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  fin_cases c
  fin_cases a <;> cases e <;> simp [midpoint, side, lastFlag] <;> omega

set_option maxHeartbeats 4000000 in
theorem midpoint_cross_iff {n k : ℕ} (f : Flag n k) (g : Flag n 1) :
    midpoint (prefixFlag f) = midpoint (lastFlag (k := k) g) ↔
      f.1.1.2.val + 1 = k ∧ f.1.1.1 = g.1.1.1 ∧ side f = 1 ∧ side g = 3 := by
  rcases f with ⟨⟨⟨r, c⟩, a⟩, e⟩
  rcases g with ⟨⟨⟨s, d⟩, b⟩, t⟩
  have hc := c.isLt
  fin_cases d
  fin_cases a <;> fin_cases b <;> cases e <;> cases t <;>
    simp [midpoint, side, prefixFlag, lastFlag, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem flag_cases {n k : ℕ} (h : Flag n (k + 1)) :
    (∃ f : Flag n k, h = prefixFlag f) ∨
      (∃ g : Flag n 1, h = lastFlag (k := k) g) := by
  rcases h with ⟨⟨⟨r, c⟩, a⟩, e⟩
  by_cases hc : c.val < k
  · exact Or.inl ⟨(((r, ⟨c.val, hc⟩), a), e), rfl⟩
  · have he : c.val = k := by omega
    right
    refine ⟨(((r, 0), a), e), ?_⟩
    simp [lastFlag, Prod.ext_iff, Fin.ext_iff, he]

def openRelation {n k : ℕ} (p : Placement n k) (f g : Flag n k) : Prop :=
  alongArc f g ∨ (atSide p f g ∧ (midpoint f).1 ≠ 2 * k)

def openConnected {n k : ℕ} (p : Placement n k) : Flag n k → Flag n k → Prop :=
  Relation.EqvGen (openRelation p)

theorem alongArc_prefix_iff {n k : ℕ} (f g : Flag n k) :
    alongArc (prefixFlag f) (prefixFlag g) ↔ alongArc f g := by
  simp only [alongArc, prefixFlag, Prod.ext_iff, Fin.castSucc_inj]

theorem openRelation_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (f g : Flag n k) (h : openRelation (restrictPlacement p) f g) :
    openRelation p (prefixFlag f) (prefixFlag g) := by
  rcases h with h | ⟨h, hcut⟩
  · exact Or.inl ((alongArc_prefix_iff f g).mpr h)
  · have hx := midpoint_x_le f
    have hlt : (midpoint f).1 < 2 * k := by omega
    refine Or.inr ⟨(atSide_prefix_iff hk p f g hlt).mpr h, ?_⟩
    rw [midpoint_prefixFlag]
    omega

theorem openConnected_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    {f g : Flag n k} (h : openConnected (restrictPlacement p) f g) :
    openConnected p (prefixFlag f) (prefixFlag g) := by
  induction h with
  | rel f g h => exact Relation.EqvGen.rel _ _ (openRelation_prefix hk p f g h)
  | refl f => exact Relation.EqvGen.refl _
  | symm f g _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans f g h _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem atSide_symmetric {n k : ℕ} (p : Placement n k) :
    ∀ ⦃f g⦄, atSide p f g → atSide p g f := by
  intro f g h
  rcases h with ⟨hne, hm, hc⟩
  refine ⟨hne.symm, hm.symm, ?_⟩
  rw [← hm]
  by_cases hmir : midpoint f ∉ internalSides n k ∨ midpoint f ∈ p.val
  · simp only [if_pos hmir] at hc ⊢
    exact hc.symm
  · simp only [if_neg hmir] at hc ⊢
    exact ⟨hc.1.symm, hc.2.symm⟩

theorem openRelation_symmetric {n k : ℕ} (p : Placement n k) :
    ∀ ⦃f g⦄, openRelation p f g → openRelation p g f := by
  intro f g h
  rcases h with ⟨he, hn⟩ | ⟨h, hc⟩
  · exact Or.inl ⟨he.symm, hn.symm⟩
  · refine Or.inr ⟨atSide_symmetric p h, ?_⟩
    rw [← h.2.1]
    exact hc

theorem cross_midpoint_at_cut {n k : ℕ} (f : Flag n k) (g : Flag n 1)
    (h : midpoint (prefixFlag f) = midpoint (lastFlag (k := k) g)) :
    (midpoint f).1 = 2 * k := by
  obtain ⟨hc, _, hs, _⟩ := (midpoint_cross_iff f g).mp h
  simp only [midpoint, hs]
  omega

theorem new_edge_from_old_interior {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (f : Flag n k) (g : Flag n (k + 1))
    (hf : (midpoint f).1 < 2 * k) (h : openRelation p (prefixFlag f) g) :
    ∃ g₀ : Flag n k, g = prefixFlag g₀ ∧ openRelation (restrictPlacement p) f g₀ := by
  rcases flag_cases g with ⟨g₀, rfl⟩ | ⟨g₁, rfl⟩
  · refine ⟨g₀, rfl, ?_⟩
    rcases h with h | ⟨h, _⟩
    · exact Or.inl ((alongArc_prefix_iff f g₀).mp h)
    · exact Or.inr ⟨(atSide_prefix_iff hk p f g₀ hf).mp h, by omega⟩
  · exfalso
    rcases h with ⟨he, _⟩ | ⟨he, _⟩
    · have hc := congrArg (fun a : Arc n (k + 1) => a.1.2.val) he
      have hlt := f.1.1.2.isLt
      change f.1.1.2.val = k at hc
      omega
    · have hc := cross_midpoint_at_cut f g₁ he.2.1
      omega

def closedAway {n k : ℕ} (p : Placement n k) (seed : Flag n k) : Prop :=
  ∀ f, openConnected p seed f → (midpoint f).1 ≠ 2 * k

theorem closedAway_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (seed : Flag n k) (closed : closedAway (restrictPlacement p) seed) :
    closedAway p (prefixFlag seed) := by
  let C : Flag n (k + 1) → Prop := fun x =>
    ∃ f : Flag n k, x = prefixFlag f ∧ openConnected (restrictPlacement p) seed f
  have edge : ∀ x y, openRelation p x y → C x → C y := by
    intro x y h hx
    obtain ⟨f, rfl, hf⟩ := hx
    have hn := closed f hf
    have hb := midpoint_x_le f
    obtain ⟨g, hg, hfg⟩ := new_edge_from_old_interior hk p f y (by omega) h
    exact ⟨g, hg, Relation.EqvGen.trans _ _ _ hf (Relation.EqvGen.rel _ _ hfg)⟩
  have invariant : ∀ x y, openConnected p x y → (C x ↔ C y) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨edge x y h, edge y x (openRelation_symmetric p h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro y hy
  have hc : C (prefixFlag seed) := ⟨seed, rfl, Relation.EqvGen.refl _⟩
  obtain ⟨f, rfl, _⟩ := (invariant _ _ hy).mp hc
  rw [midpoint_prefixFlag]
  have hf := midpoint_x_le f
  omega

theorem closedAway_not_singleLoop {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) (seed : Flag n k) (closed : closedAway p seed) :
    ¬ singleLoop p := by
  have edge : ∀ x y, (alongArc x y ∨ atSide p x y) →
      openConnected p seed x → openConnected p seed y := by
    intro x y h hx
    have hcut := closed x hx
    apply Relation.EqvGen.trans _ _ _ hx
    apply Relation.EqvGen.rel
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hcut⟩
  have symmetric : ∀ ⦃x y⦄, (alongArc x y ∨ atSide p x y) →
      (alongArc y x ∨ atSide p y x) := by
    intro x y h
    rcases h with ⟨he, hn⟩ | h
    · exact Or.inl ⟨he.symm, hn.symm⟩
    · exact Or.inr (atSide_symmetric p h)
  have invariant : ∀ x y, connected p x y →
      (openConnected p seed x ↔ openConnected p seed y) := by
    intro x y h
    induction h with
    | rel x y h => exact ⟨edge x y h, edge y x (symmetric h)⟩
    | refl x => exact Iff.rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let endpoint : Flag n k := (((⟨0, by omega⟩, ⟨k - 1, by omega⟩), 0), true)
  have he : (midpoint endpoint).1 = 2 * k := by
    norm_num [endpoint, midpoint, side]
    omega
  intro h
  have reach := (invariant seed endpoint (h.2 seed endpoint)).mp (Relation.EqvGen.refl _)
  exact closed endpoint reach he

def meetsCut {n k : ℕ} (p : Placement n k) : Prop :=
  ∀ f, ∃ g, (midpoint g).1 = 2 * k ∧ openConnected p f g

theorem singleLoop_prefix_meetsCut {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (single : singleLoop p) :
    meetsCut (restrictPlacement p) := by
  classical
  intro f
  by_contra h
  have closed : closedAway (restrictPlacement p) f := by
    intro g hg hcut
    exact h ⟨g, hcut, hg⟩
  have hn : 1 ≤ n := by
    have hr := f.1.1.1.isLt
    omega
  exact closedAway_not_singleLoop hn (by omega) p (prefixFlag f)
    (closedAway_prefix hk p f closed) single

abbrev CutBoundary (n k : ℕ) := {f : Flag n (k + 1) // 2 * k ≤ (midpoint f).1}

def oldRegionRelation {n k : ℕ} (p : Placement n (k + 1))
    (x y : Flag n (k + 1)) : Prop :=
  ∃ f g : Flag n k, x = prefixFlag f ∧ y = prefixFlag g ∧
    openConnected (restrictPlacement p) f g

def boundaryRelation {n k : ℕ} (p : Placement n (k + 1))
    (x y : CutBoundary n k) : Prop := openRelation p x.val y.val

theorem flag_below_cut_is_old {n k : ℕ} (x : Flag n (k + 1))
    (hx : (midpoint x).1 < 2 * k) : ∃ f : Flag n k, x = prefixFlag f := by
  rcases flag_cases x with h | ⟨g, rfl⟩
  · exact h
  · rw [midpoint_lastFlag] at hx
    dsimp at hx
    omega

theorem openRelation_expansion {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) {x y : Flag n (k + 1)} (h : openRelation p x y) :
    A400778Research.expanded (oldRegionRelation p)
      (Subtype.val : CutBoundary n k → Flag n (k + 1)) (boundaryRelation p) x y := by
  by_cases hx : 2 * k ≤ (midpoint x).1
  · by_cases hy : 2 * k ≤ (midpoint y).1
    · exact Or.inr ⟨⟨x, hx⟩, ⟨y, hy⟩, h, rfl, rfl⟩
    · obtain ⟨f, rfl⟩ := flag_below_cut_is_old y (by omega)
      have hf : (midpoint f).1 < 2 * k := by
        rw [midpoint_prefixFlag] at hy
        omega
      obtain ⟨g, rfl, hfg⟩ := new_edge_from_old_interior hk p f x hf
        (openRelation_symmetric p h)
      exact Or.inl ⟨g, f, rfl, rfl,
        Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ hfg)⟩
  · obtain ⟨f, rfl⟩ := flag_below_cut_is_old x (by omega)
    have hf : (midpoint f).1 < 2 * k := by
      rw [midpoint_prefixFlag] at hx
      omega
    obtain ⟨g, rfl, hfg⟩ := new_edge_from_old_interior hk p f y hf h
    exact Or.inl ⟨f, g, rfl, rfl, Relation.EqvGen.rel _ _ hfg⟩

theorem openConnected_expansion_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (x y : Flag n (k + 1)) :
    openConnected p x y ↔
      Relation.EqvGen (A400778Research.expanded (oldRegionRelation p)
        (Subtype.val : CutBoundary n k → Flag n (k + 1)) (boundaryRelation p)) x y := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ h => openRelation_expansion hk p h) _ _
  · intro h
    induction h with
    | rel x y h =>
      rcases h with ⟨f, g, rfl, rfl, hfg⟩ | ⟨b, c, hbc, rfl, rfl⟩
      · exact openConnected_prefix hk p hfg
      · exact Relation.EqvGen.rel _ _ hbc
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

theorem oldRegion_covers_cut {n k : ℕ} (p : Placement n (k + 1))
    (live : meetsCut (restrictPlacement p)) :
    ∀ x : Flag n (k + 1), ∃ b : CutBoundary n k,
      Relation.EqvGen (oldRegionRelation p) x b.val := by
  intro x
  rcases flag_cases x with ⟨f, rfl⟩ | ⟨g, rfl⟩
  · obtain ⟨h, hh, hfh⟩ := live f
    have hb : 2 * k ≤ (midpoint (prefixFlag h)).1 := by
      rw [midpoint_prefixFlag, hh]
    exact ⟨⟨prefixFlag h, hb⟩,
      Relation.EqvGen.rel _ _ ⟨f, h, rfl, rfl, hfh⟩⟩
  · have hb : 2 * k ≤ (midpoint (lastFlag (k := k) g)).1 := by
      rw [midpoint_lastFlag]
      dsimp
      omega
    exact ⟨⟨lastFlag g, hb⟩, Relation.EqvGen.refl _⟩

/-- Exact geometric elimination of the old interior, for arbitrary width and
length. The retained graph contains only the cut and the newly added column. -/
theorem cut_connectivity_iff {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (b c : CutBoundary n k) :
    openConnected p b.val c.val ↔
      Relation.EqvGen (A400778Research.compressed (oldRegionRelation p)
        (Subtype.val : CutBoundary n k → Flag n (k + 1)) (boundaryRelation p)) b c := by
  exact (openConnected_expansion_iff hk p b.val c.val).trans
    (A400778Research.boundary_connectivity_iff (oldRegion_covers_cut p live) b c)

theorem oldRegionRelation_symm {n k : ℕ} (p : Placement n (k + 1))
    {x y : Flag n (k + 1)} (h : oldRegionRelation p x y) : oldRegionRelation p y x := by
  obtain ⟨f, g, rfl, rfl, hfg⟩ := h
  exact ⟨g, f, rfl, rfl, Relation.EqvGen.symm _ _ hfg⟩

theorem oldRegionRelation_trans {n k : ℕ} (p : Placement n (k + 1))
    {x y z : Flag n (k + 1)} (h₁ : oldRegionRelation p x y)
    (h₂ : oldRegionRelation p y z) : oldRegionRelation p x z := by
  obtain ⟨f, g, rfl, rfl, hfg⟩ := h₁
  obtain ⟨g', h, hgg', rfl, hgh⟩ := h₂
  have he : g = g' := prefixFlag_injective hgg'
  subst g'
  exact ⟨f, h, rfl, rfl, Relation.EqvGen.trans _ _ _ hfg hgh⟩

theorem oldRegion_eqvGen_iff {n k : ℕ} (p : Placement n (k + 1))
    (x y : Flag n (k + 1)) :
    Relation.EqvGen (oldRegionRelation p) x y ↔ x = y ∨ oldRegionRelation p x y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact Or.inr h
    | refl x => exact Or.inl rfl
    | symm x y _ ih =>
      rcases ih with he | hr
      · exact Or.inl he.symm
      · exact Or.inr (oldRegionRelation_symm p hr)
    | trans x y z _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁
      · exact ih₂
      rcases ih₂ with rfl | h₂
      · exact Or.inr h₁
      · exact Or.inr (oldRegionRelation_trans p h₁ h₂)
  · rintro (rfl | h)
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h

def localCutRelation {n k : ℕ} (p : Placement n (k + 1))
    (b c : CutBoundary n k) : Prop :=
  oldRegionRelation p b.val c.val ∨ openRelation p b.val c.val

theorem cut_connectivity_reduced {n k : ℕ} (hk : 1 ≤ k)
    (p : Placement n (k + 1)) (live : meetsCut (restrictPlacement p))
    (b c : CutBoundary n k) :
    openConnected p b.val c.val ↔ Relation.EqvGen (localCutRelation p) b c := by
  rw [cut_connectivity_iff hk p live]
  constructor
  · intro h
    induction h with
    | rel b c h =>
      rcases h with hold | hnew
      · rcases (oldRegion_eqvGen_iff p b.val c.val).mp hold with he | hr
        · have he' : b = c := Subtype.ext he
          subst c
          exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel _ _ (Or.inl hr)
      · exact Relation.EqvGen.rel _ _ (Or.inr hnew)
    | refl b => exact Relation.EqvGen.refl _
    | symm b c _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans b c d _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · apply Relation.EqvGen.mono
    intro b c h
    rcases h with h | h
    · exact Or.inl (Relation.EqvGen.rel _ _ h)
    · exact Or.inr h

#print axioms prefixFlag_injective
#print axioms atSide_prefix_iff
#print axioms midpoint_cross_iff
#print axioms openConnected_prefix
#print axioms closedAway_prefix
#print axioms closedAway_not_singleLoop
#print axioms singleLoop_prefix_meetsCut
#print axioms cut_connectivity_iff
#print axioms cut_connectivity_reduced

end OMA.S_oeis_a400778
