import Mathlib.Data.List.Defs
import Mathlib.Data.Int.Basic

namespace A097399Numeric

def det (n : ℤ) (l : List ℤ) : ℤ :=
  let a := n + l.getD 0 0
  let b := n + l.getD 1 0
  let c := n + l.getD 2 0
  let d := n + l.getD 3 0
  let e := n + l.getD 4 0
  let f := n + l.getD 5 0
  let g := n + l.getD 6 0
  let h := n + l.getD 7 0
  let i := n + l.getD 8 0
  a * (e*i-f*h) - b * (d*i-f*g) + c * (d*h-e*g)

def slope (l : List ℤ) : ℤ := det 1 l - det 0 l

def fastSlope (l : List ℤ) : ℤ :=
  let da := l.getD 3 0 - l.getD 0 0
  let eb := l.getD 4 0 - l.getD 1 0
  let fc := l.getD 5 0 - l.getD 2 0
  let ga := l.getD 6 0 - l.getD 0 0
  let hb := l.getD 7 0 - l.getD 1 0
  let ic := l.getD 8 0 - l.getD 2 0
  (eb-da)*(ic-ga)-(fc-da)*(hb-ga)

def bounds (l : List ℤ) : Bool :=
  let b := det 0 l
  let s := fastSlope l
  decide (b ≤ 86 ∧ s+b ≤ 104 ∧ 2*s+b ≤ 172 ∧ 12*s+b ≤ 972 ∧ s ≤ 81)


def checkTree : ℕ → List ℤ → List ℤ → Bool
  | 0, acc, _ => bounds acc
  | k+1, acc, rest => rest.all (fun x => checkTree k (acc ++ [x]) (rest.erase x))

end A097399Numeric
