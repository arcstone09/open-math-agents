import TransitionGraphs

/-! Compact, untrusted path certificates.  Base-(N+1) digits encode vertex
numbers plus one; zero separates paths.  No graph property is assumed here:
the ordinary validListForest and outcomeCheck tests still certify every case. -/

namespace OMA.S_oeis_a400778
open A400778Research

def pathDigits (base : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | fuel + 1, code => code % base :: pathDigits base fuel (code / base)

def pathLabels : List ℕ → ℕ → ℕ → ℕ → List (ℕ × (ℕ × ℕ × ℕ))
  | [], _, _, _ => []
  | 0 :: rest, _, _, _ => pathLabels rest 0 0 0
  | (v + 1) :: rest, root, previous, depth =>
    let r := if depth = 0 then v else root
    let p := if depth = 0 then v else previous
    (v, (r, p, depth)) :: pathLabels rest r v (depth + 1)

def packedLabels (N code : ℕ) : List (ℕ × (ℕ × ℕ × ℕ)) :=
  pathLabels (pathDigits (N + 1) (2 * N) code) 0 0 0

def packedLabel (N code v : ℕ) : ℕ × ℕ × ℕ :=
  ((packedLabels N code).find? (fun e => e.1 == v)).map Prod.snd |>.getD (v, v, 0)

def packedForest {N : ℕ} (code : ℕ) : ComponentForest (Fin N) where
  root a := ⟨(packedLabel N code a.val).1 % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  parent a := ⟨(packedLabel N code a.val).2.1 % N, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩
  rank a := (packedLabel N code a.val).2.2

#print axioms packedForest
end OMA.S_oeis_a400778
