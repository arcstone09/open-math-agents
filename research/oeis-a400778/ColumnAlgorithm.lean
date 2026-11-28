import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.VecNotation

/-!
Executable endpoint splicing for one literal column. The finite certificates
are kept separately. Relating this algorithm to arbitrary full placements is
an additional theorem, not a definition of the original mirror count.
-/

namespace A400778Research

abbrev EndPairs := List (ℕ × ℕ)

def partner : EndPairs → ℕ → Option ℕ
  | [], _ => none
  | (a, b) :: rest, x =>
    if x = a then some b else if x = b then some a else partner rest x

def splice (pairs : EndPairs) (a b : ℕ) : Option EndPairs := do
  let x ← partner pairs a
  let y ← partner pairs b
  if x = b then none else
    some ((x, y) :: pairs.filter (fun p =>
      p.1 != a && p.2 != a && p.1 != b && p.2 != b))

def operations (n : ℕ) (first : Bool) (mask : ℕ) : EndPairs :=
  let old := if first then 0 else 2 * n
  let west := (List.range n).flatMap fun r =>
    let p := old + 8 * r
    if first then [(p + 6, p + 5)] else
    if mask.testBit r then [(2 * r, 2 * r + 1), (p + 6, p + 5)] else
      [(2 * r, p + 5), (2 * r + 1, p + 6)]
  let border := [(old, old + 7), (old + 8 * (n - 1) + 4, old + 8 * (n - 1) + 3)]
  let vertical := (List.range (n - 1)).flatMap fun r =>
    let p := old + 8 * r
    let q := old + 8 * (r + 1)
    if mask.testBit ((if first then 0 else n) + r) then
      [(p + 4, p + 3), (q, q + 7)] else [(p + 4, q), (p + 3, q + 7)]
  west ++ border ++ vertical

def initialPairs (n : ℕ) (state : Option (List ℕ)) : EndPairs :=
  let old := if state.isNone then 0 else 2 * n
  let past := match state with
    | none => []
    | some s => (List.range (2 * n)).filterMap fun i =>
      let j := s.getD i 0
      if i < j then some (i, j) else none
  past ++ (List.range n).flatMap (fun r => (List.range 4).map fun a =>
    (old + 8 * r + 2 * a, old + 8 * r + 2 * a + 1))

def column (n : ℕ) (state : Option (List ℕ)) (mask : ℕ) : Option (List ℕ) := do
  let old := if state.isNone then 0 else 2 * n
  let pairs ← (operations n state.isNone mask).foldl
    (fun acc ab => acc.bind (fun pairs => splice pairs ab.1 ab.2))
    (some (initialPairs n state))
  (List.range (2 * n)).mapM fun i => do
    let mate ← partner pairs (old + 8 * (i / 2) + if i % 2 = 0 then 1 else 2)
    pure ((mate - old) / 8 * 2 + if (mate - old) % 8 = 1 then 0 else 1)

end A400778Research
