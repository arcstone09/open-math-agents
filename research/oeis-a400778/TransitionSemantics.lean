import TransitionGraphs
import MaskChoices

namespace OMA.S_oeis_a400778

open A400778Research

def Represents {n k : ℕ} (hk : 1 ≤ k) (p : Placement n k) (s : List ℕ) : Prop :=
  meetsCut p ∧ ∀ a b, oldBoundaryRelation hk p a b ↔ stateEndRelation s a b

theorem meetsCut_prefix {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (live : meetsCut p) : meetsCut (restrictPlacement p) := by
  classical
  intro f
  by_contra h
  have oldClosed : closedAway (restrictPlacement p) f := by
    intro g hg hcut
    exact h ⟨g, hcut, hg⟩
  have newClosed := closedAway_prefix hk p f oldClosed
  obtain ⟨g, hg, hfg⟩ := live (prefixFlag f)
  exact newClosed g hfg hg

theorem step_numeric_connectivity {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (s : List ℕ) (mask : ℕ) (hs : Represents hk (restrictPlacement p) s)
    (hm : extractNewChoice p = maskChoice n mask) (a b : Fin (10 * n)) :
    openConnected p (cutFlag hk ((cutNumberEquiv n).symm a))
        (cutFlag hk ((cutNumberEquiv n).symm b)) ↔
      Relation.EqvGen (transitionGraph n s mask) a b := by
  have h := indexed_cut_connectivity hk p hs.1
    ((cutNumberEquiv n).symm a) ((cutNumberEquiv n).symm b)
  rw [eqvGen_equiv_iff (cutNumberEquiv n).symm] at h
  have hr : oldBoundaryRelation hk (restrictPlacement p) = stateEndRelation s := by
    funext x y
    exact propext (hs.2 x y)
  have he : (fun x y => normalizedCutRelation (oldBoundaryRelation hk (restrictPlacement p))
      (normalizePlacement p) ((cutNumberEquiv n).symm x) ((cutNumberEquiv n).symm y)) =
        transitionGraph n s mask := by
    funext x y
    apply propext
    simp only [transitionGraph, normalizedCutRelation, hr,
      openRelation_normalized_mask hk p mask hm]
  rwa [he] at h

theorem finalVertex_eq {n : ℕ} (b : Fin n × Bool) :
    cutNumberEquiv n (finalIndex b) = finalVertex (endNumberEquiv n b) := by
  rcases b with ⟨r, b⟩
  cases b <;> apply Fin.ext <;>
    simp [cutNumberEquiv, finalIndex, finalVertex, flagNumberEquiv,
      endNumberEquiv, finProdFinEquiv, boolFinTwo, eastFlag] <;> omega

theorem numeric_finalFlag {n k : ℕ} (hk : 1 ≤ k) (b : Fin n × Bool) :
    cutFlag hk ((cutNumberEquiv n).symm (finalVertex (endNumberEquiv n b))) =
      eastFlag (k := k + 1) (by omega) b := by
  rw [← finalVertex_eq, Equiv.symm_apply_apply, cutFlag_finalIndex]

def NumericOutcome (n : ℕ) (s : List ℕ) (mask : ℕ) (outcome : Option (List ℕ)) : Prop :=
  match outcome with
  | none => ∃ a : Fin (10 * n), ∀ b : Fin (2 * n),
      ¬ Relation.EqvGen (transitionGraph n s mask) a (finalVertex b)
  | some t =>
      (∀ a : Fin (10 * n), ∃ b : Fin (2 * n),
        Relation.EqvGen (transitionGraph n s mask) a (finalVertex b)) ∧
      (∀ a b : Fin (2 * n),
        Relation.EqvGen (transitionGraph n s mask) (finalVertex a) (finalVertex b) ↔
          a = b ∨ t.getD a.val 0 = b.val)

theorem outcomeCheck_sound {n : ℕ} {s : List ℕ} {mask : ℕ}
    (c : ComponentForest (Fin (10 * n))) (outcome : Option (List ℕ))
    (roots : ∀ a b, Relation.EqvGen (transitionGraph n s mask) a b ↔ c.root a = c.root b)
    (checked : outcomeCheck c outcome) : NumericOutcome n s mask outcome := by
  cases outcome <;> simpa only [NumericOutcome, outcomeCheck, roots] using checked

theorem represents_step_some {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (s t : List ℕ) (mask : ℕ) (hs : Represents hk (restrictPlacement p) s)
    (hm : extractNewChoice p = maskChoice n mask)
    (out : NumericOutcome n s mask (some t)) :
    Represents (k := k + 1) (by omega) p t := by
  constructor
  · intro f
    obtain ⟨a, hfa⟩ := openConnected_reaches_cut hk p hs.1 f
    obtain ⟨b, hab⟩ := out.1 (cutNumberEquiv n a)
    let e := (endNumberEquiv n).symm b
    have he : endNumberEquiv n e = b := (endNumberEquiv n).apply_symm_apply b
    have hab' := (step_numeric_connectivity hk p s mask hs hm
      (cutNumberEquiv n a) (finalVertex b)).mpr hab
    rw [Equiv.symm_apply_apply, ← he, numeric_finalFlag hk] at hab'
    refine ⟨eastFlag (k := k + 1) (by omega) e, ?_, ?_⟩
    · simp only [midpoint_eastFlag]
    · exact Relation.EqvGen.trans _ _ _ hfa hab'
  · intro a b
    have h := step_numeric_connectivity hk p s mask hs hm
      (finalVertex (endNumberEquiv n a)) (finalVertex (endNumberEquiv n b))
    rw [numeric_finalFlag hk, numeric_finalFlag hk] at h
    exact h.trans ((out.2 (endNumberEquiv n a) (endNumberEquiv n b)).trans (by
      simp only [stateEndRelation, Equiv.apply_eq_iff_eq]))

theorem represents_step_none {n k : ℕ} (hk : 1 ≤ k) (p : Placement n (k + 1))
    (s : List ℕ) (mask : ℕ) (hs : Represents hk (restrictPlacement p) s)
    (hm : extractNewChoice p = maskChoice n mask)
    (out : NumericOutcome n s mask none) : ¬ meetsCut p := by
  intro live
  obtain ⟨a, ha⟩ := out
  obtain ⟨g, hg, hag⟩ := live (cutFlag hk ((cutNumberEquiv n).symm a))
  let b : Fin n × Bool := (g.1.1.1, !g.2)
  have hb : eastFlag (k := k + 1) (by omega) b = g := eastFlag_decode (by omega) g hg
  apply ha (endNumberEquiv n b)
  apply (step_numeric_connectivity hk p s mask hs hm a (finalVertex (endNumberEquiv n b))).mp
  rwa [numeric_finalFlag hk, hb]

#print axioms step_numeric_connectivity
#print axioms represents_step_some
#print axioms represents_step_none

end OMA.S_oeis_a400778
