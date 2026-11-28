import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! Counting labelled products by a partial state transition.  The theorem
does not assume a recurrence: it proves the recurrence by an explicit
bijection of the fibres. Concrete geometric soundness is supplied separately. -/

namespace A400778Research

variable {A B S : Type*}

noncomputable def optionStepFiberEquiv (f : A → Option S) (step : S → B → Option S) (target : S) :
    {ab : A × B // (f ab.1).bind (fun s => step s ab.2) = some target} ≃
      Σ s : S, {a : A // f a = some s} × {b : B // step s b = some target} := by
  let F : (Σ s : S, {a : A // f a = some s} × {b : B // step s b = some target}) →
      {ab : A × B // (f ab.1).bind (fun s => step s ab.2) = some target} :=
    fun q => ⟨(q.2.1.val, q.2.2.val), by simp [q.2.1.property, q.2.2.property]⟩
  refine (Equiv.ofBijective F ⟨?_, ?_⟩).symm
  · intro x y h
    rcases x with ⟨i, a, b⟩
    rcases y with ⟨j, a', b'⟩
    have ha : a.val = a'.val := congrArg (fun z => z.val.1) h
    have hb : b.val = b'.val := congrArg (fun z => z.val.2) h
    have hij : i = j := by
      apply Option.some.inj
      rw [← a.property, ← a'.property, ha]
    subst j
    have haa : a = a' := Subtype.ext ha
    have hbb : b = b' := Subtype.ext hb
    subst a'
    subst b'
    rfl
  · rintro ⟨⟨a, b⟩, h⟩
    cases hf : f a with
    | none => simp [hf] at h
    | some s =>
      have hs : step s b = some target := by simpa [hf] using h
      exact ⟨⟨s, ⟨a, hf⟩, ⟨b, hs⟩⟩, rfl⟩

theorem optionStep_count [Finite A] [Finite B] [Fintype S]
    (f : A → Option S) (step : S → B → Option S) (target : S) :
    Nat.card {ab : A × B // (f ab.1).bind (fun s => step s ab.2) = some target} =
      ∑ s : S, Nat.card {a : A // f a = some s} * Nat.card {b : B // step s b = some target} := by
  rw [Nat.card_congr (optionStepFiberEquiv f step target), Nat.card_sigma]
  simp only [Nat.card_prod]

noncomputable def acceptedFiberEquiv (f : A → Option S) (accept : S → Bool) :
    {a : A // ∃ s, f a = some s ∧ accept s = true} ≃
      Σ s : S, {a : A // f a = some s} × {u : Unit // accept s = true} := by
  let F : (Σ s : S, {a : A // f a = some s} × {u : Unit // accept s = true}) →
      {a : A // ∃ s, f a = some s ∧ accept s = true} :=
    fun q => ⟨q.2.1.val, q.1, q.2.1.property, q.2.2.property⟩
  refine (Equiv.ofBijective F ⟨?_, ?_⟩).symm
  · intro x y h
    rcases x with ⟨i, a, b⟩
    rcases y with ⟨j, a', b'⟩
    have ha : a.val = a'.val := congrArg Subtype.val h
    have hij : i = j := by
      apply Option.some.inj
      rw [← a.property, ← a'.property, ha]
    subst j
    have haa : a = a' := Subtype.ext ha
    have hbb : b = b' := Subsingleton.elim _ _
    subst a'
    subst b'
    rfl
  · rintro ⟨a, s, hs, hw⟩
    exact ⟨⟨s, ⟨a, hs⟩, ⟨(), hw⟩⟩, rfl⟩

theorem accepted_count [Finite A] [Fintype S] (f : A → Option S) (accept : S → Bool) :
    Nat.card {a : A // ∃ s, f a = some s ∧ accept s = true} =
      ∑ s : S, Nat.card {a : A // f a = some s} * (if accept s then 1 else 0) := by
  rw [Nat.card_congr (acceptedFiberEquiv f accept), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_prod]
  congr 1
  cases h : accept s <;> simp [h, Nat.card_eq_fintype_card]

#print axioms optionStep_count
#print axioms accepted_count

end A400778Research
