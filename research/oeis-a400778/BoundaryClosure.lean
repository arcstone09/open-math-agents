import FullBoundary

/-! Closing the east boundary depends only on the old boundary connectivity. -/

namespace OMA.S_oeis_a400778

def reflectEnds {n : ℕ} (a b : Fin n × Bool) : Prop := a.1 = b.1 ∧ a.2 ≠ b.2

theorem atSide_eastFlag_iff {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (a b : Fin n × Bool) : atSide p (eastFlag hk a) (eastFlag hk b) ↔ reflectEnds a b := by
  have hn : midpoint (eastFlag hk a) ∉ internalSides n k := by
    intro h
    have he := internalSides_x_lt h
    rw [midpoint_eastFlag] at he
    omega
  unfold atSide
  rw [if_pos (Or.inl hn)]
  simp only [midpoint_eastFlag,
    (eastFlag_injective hk).ne_iff]
  rcases a with ⟨r, a⟩
  rcases b with ⟨s, b⟩
  cases a <;> cases b <;>
    simp [eastFlag, reflectEnds, Prod.ext_iff, Fin.ext_iff] <;> omega

theorem fullRelation_east_expansion {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    {f g : Flag n k} (h : fullRelation p f g) :
    A400778Research.expanded (openRelation p) (eastFlag hk) reflectEnds f g := by
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · by_cases hf : (midpoint f).1 = 2 * k
    · have hg : (midpoint g).1 = 2 * k := by rw [← h.2.1]; exact hf
      let a : Fin n × Bool := (f.1.1.1, !f.2)
      let b : Fin n × Bool := (g.1.1.1, !g.2)
      have ha : eastFlag hk a = f := eastFlag_decode hk f hf
      have hb : eastFlag hk b = g := eastFlag_decode hk g hg
      have hab : reflectEnds a b := (atSide_eastFlag_iff hk p a b).mp (by rwa [ha, hb])
      exact Or.inr ⟨a, b, hab, ha.symm, hb.symm⟩
    · exact Or.inl (Or.inr ⟨h, hf⟩)

theorem connected_east_expansion_iff {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (f g : Flag n k) : connected p f g ↔
      Relation.EqvGen (A400778Research.expanded (openRelation p) (eastFlag hk) reflectEnds) f g := by
  constructor
  · exact Relation.EqvGen.mono (fun _ _ h => fullRelation_east_expansion hk p h) _ _
  · apply Relation.EqvGen.mono
    intro f g h
    rcases h with h | ⟨a, b, hab, rfl, rfl⟩
    · exact h.imp_right And.left
    · exact Or.inr ((atSide_eastFlag_iff hk p a b).mpr hab)

theorem meetsCut_east_cover {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k)
    (live : meetsCut p) : ∀ f, ∃ b : Fin n × Bool, openConnected p f (eastFlag hk b) := by
  intro f
  obtain ⟨g, hg, hfg⟩ := live f
  refine ⟨(g.1.1.1, !g.2), ?_⟩
  rwa [eastFlag_decode hk g hg]

theorem singleLoop_meetsCut {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) (single : singleLoop p) : meetsCut p := by
  classical
  intro f
  by_contra h
  have closed : closedAway p f := by
    intro g hg hcut
    exact h ⟨g, hcut, hg⟩
  exact closedAway_not_singleLoop hn hk p f closed single

theorem singleLoop_iff_boundary {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (p : Placement n k) :
    singleLoop p ↔ meetsCut p ∧ ∀ a b : Fin n × Bool,
      Relation.EqvGen (fun x y => oldBoundaryRelation hk p x y ∨ reflectEnds x y) a b := by
  constructor
  · intro h
    have live := singleLoop_meetsCut hn hk p h
    refine ⟨live, ?_⟩
    apply (A400778Research.full_connectivity_iff (meetsCut_east_cover hk p live)).mp
    intro f g
    exact (connected_east_expansion_iff hk p f g).mp (h.2 f g)
  · rintro ⟨live, h⟩
    refine ⟨⟨eastFlag hk (⟨0, by omega⟩, false)⟩, ?_⟩
    intro f g
    apply (connected_east_expansion_iff hk p f g).mpr
    exact (A400778Research.full_connectivity_iff (meetsCut_east_cover hk p live)).mpr h f g

#print axioms singleLoop_iff_boundary

end OMA.S_oeis_a400778
