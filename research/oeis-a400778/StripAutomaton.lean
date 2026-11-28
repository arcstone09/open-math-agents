import FirstSemantics
import TransferCounting

/-! A finite automaton certified against the original mirror placements.
The cardinality recurrence is derived from bijections of actual placements.
Concrete instances must supply all initial, transition and closing proofs. -/

namespace OMA.S_oeis_a400778
open A400778Research

structure StripAutomaton (n d i b : ℕ) where
  positive : 1 ≤ n
  state : Fin d → List ℕ
  initialChoice : Fin i ≃ Placement n 1
  columnChoice : Fin b ≃ NewChoice n
  start : Fin i → Fin d
  step : Fin d → Fin b → Option (Fin d)
  accept : Fin d → Bool
  initial_valid : ∀ x, Represents (k := 1) (by decide) (initialChoice x) (state (start x))
  step_valid : ∀ k (hk : 1 ≤ k) (p : Placement n (k + 1)) s x,
    Represents hk (restrictPlacement p) (state s) → extractNewChoice p = columnChoice x →
    match step s x with
    | none => ¬ meetsCut p
    | some t => Represents (k := k + 1) (by omega) p (state t)
  closing_valid : ∀ s,
    (∀ a b : Fin (2 * n), Relation.EqvGen (closingGraph n (state s)) a b) ↔ accept s = true

namespace StripAutomaton
variable {n d i b : ℕ} (M : StripAutomaton n d i b)

noncomputable def classify : (j : ℕ) → Placement n (j + 1) → Option (Fin d)
  | 0, p => some (M.start (M.initialChoice.symm p))
  | j + 1, p => (classify j (restrictPlacement p)).bind
      (fun s => M.step s (M.columnChoice.symm (extractNewChoice p)))

theorem classify_sound (j : ℕ) (p : Placement n (j + 1)) :
    match M.classify j p with
    | none => ¬ meetsCut p
    | some s => Represents (k := j + 1) (by omega) p (M.state s) := by
  induction j with
  | zero =>
    simpa only [classify, Equiv.apply_symm_apply] using
      M.initial_valid (M.initialChoice.symm p)
  | succ j ih =>
    simp only [classify]
    cases hold : M.classify j (restrictPlacement p) with
    | none =>
      simp only [Option.bind_none]
      intro live
      have bad := ih (restrictPlacement p)
      rw [hold] at bad
      exact bad (meetsCut_prefix (by omega) p live)
    | some s =>
      simp only [Option.bind_some]
      apply M.step_valid (j + 1) (by omega) p s
      · have hs := ih (restrictPlacement p)
        simpa only [hold] using hs
      · exact (M.columnChoice.apply_symm_apply _).symm

theorem singleLoop_classified (j : ℕ) (p : Placement n (j + 1)) :
    singleLoop p ↔ ∃ s, M.classify j p = some s ∧ M.accept s = true := by
  have hs := M.classify_sound j p
  cases h : M.classify j p with
  | none =>
    rw [h] at hs
    constructor
    · intro single
      exact False.elim (hs (singleLoop_meetsCut M.positive (by omega) p single))
    · rintro ⟨s, hsome, _⟩
      simp only [h, reduceCtorEq] at hsome
  | some s =>
    rw [h] at hs
    rw [represented_singleLoop M.positive (by omega) p (M.state s) hs, M.closing_valid]
    simp [h]

noncomputable def placementStepEquiv (j : ℕ) :
    Placement n (j + 1 + 1) ≃ Placement n (j + 1) × Fin b :=
  (normalizedPlacementEquiv n (j + 1) (by omega)).trans
    (Equiv.prodCongr (Equiv.refl _) M.columnChoice.symm)

noncomputable def stateCount (j : ℕ) (s : Fin d) : ℕ :=
  Nat.card {p : Placement n (j + 1) // M.classify j p = some s}

noncomputable def pulledFiberEquiv {A B C : Type*} (e : A ≃ B) (f : B → C) (c : C) :
    {a : A // f (e a) = c} ≃ {b : B // f b = c} where
  toFun a := ⟨e a.val, a.property⟩
  invFun b := ⟨e.symm b.val, by simpa only [Equiv.apply_symm_apply] using b.property⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

theorem stateCount_zero (s : Fin d) :
    M.stateCount 0 s = Nat.card {x : Fin i // M.start x = s} := by
  unfold stateCount
  have h := Nat.card_congr (pulledFiberEquiv M.initialChoice.symm M.start s)
  simpa only [classify, Option.some.injEq] using h

theorem stateCount_succ (j : ℕ) (t : Fin d) :
    M.stateCount (j + 1) t =
      ∑ s : Fin d, M.stateCount j s * Nat.card {x : Fin b // M.step s x = some t} := by
  let f : Placement n (j + 1) × Fin b → Option (Fin d) :=
    fun px => (M.classify j px.1).bind (fun s => M.step s px.2)
  have h := Nat.card_congr (pulledFiberEquiv (M.placementStepEquiv j) f (some t))
  change M.stateCount (j + 1) t = Nat.card {px // f px = some t} at h
  rw [h]
  exact optionStep_count (M.classify j) M.step t

theorem T_eq_stateCount (j : ℕ) :
    T n (j + 1) = ∑ s : Fin d, M.stateCount j s * (if M.accept s then 1 else 0) := by
  have e : {p : Placement n (j + 1) // singleLoop p} ≃
      {p : Placement n (j + 1) // ∃ s, M.classify j p = some s ∧ M.accept s = true} :=
    Equiv.subtypeEquivRight (M.singleLoop_classified j)
  change Nat.card _ = _
  rw [Nat.card_congr e]
  exact accepted_count (M.classify j) M.accept

theorem stateCount_evolve (A : Matrix (Fin d) (Fin d) ℤ) (v : Fin d → ℤ)
    (initial : ∀ s, (Nat.card {x : Fin i // M.start x = s} : ℤ) = v s)
    (transition : ∀ s t, (Nat.card {x : Fin b // M.step s x = some t} : ℤ) = A s t)
    (j : ℕ) : (fun s => (M.stateCount j s : ℤ)) = evolve A v j := by
  induction j with
  | zero => funext s; simpa only [evolve, M.stateCount_zero] using initial s
  | succ j ih =>
    funext t
    rw [M.stateCount_succ]
    simp only [Nat.cast_sum, Nat.cast_mul, transition, evolve, Matrix.vecMul, dotProduct]
    exact Finset.sum_congr rfl (fun s _ => by rw [congrFun ih s])

theorem T_eq_evolve (A : Matrix (Fin d) (Fin d) ℤ) (v w : Fin d → ℤ)
    (initial : ∀ s, (Nat.card {x : Fin i // M.start x = s} : ℤ) = v s)
    (transition : ∀ s t, (Nat.card {x : Fin b // M.step s x = some t} : ℤ) = A s t)
    (closing : ∀ s, (if M.accept s then (1 : ℤ) else 0) = w s) (j : ℕ) :
    (T n (j + 1) : ℤ) = evolve A v j ⬝ᵥ w := by
  rw [M.T_eq_stateCount]
  have he := M.stateCount_evolve A v initial transition j
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    closing, dotProduct]
  exact Finset.sum_congr rfl (fun s _ => by rw [congrFun he s])

#print axioms classify_sound
#print axioms stateCount_succ
#print axioms T_eq_evolve
end StripAutomaton
end OMA.S_oeis_a400778
