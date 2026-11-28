import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

namespace A097399Series

def answer (n : ℕ) : ℤ :=
  if n = 0 then 86 else if n = 1 then 104 else if n ≤ 12 then 80*n+12 else 81*n

set_option maxHeartbeats 2000000 in
theorem answer_series :
    PowerSeries.mk answer * (1 - PowerSeries.X)^2 =
      PowerSeries.X^13 + 12*PowerSeries.X^3 + 50*PowerSeries.X^2 -
        68*PowerSeries.X + (86 : PowerSeries ℤ) := by
  have expand (f : PowerSeries ℤ) :
      f * (1 - PowerSeries.X)^2 =
        f - (f*PowerSeries.X + f*PowerSeries.X) + (f*PowerSeries.X)*PowerSeries.X := by ring
  rw [expand]
  have c12 : (12 : PowerSeries ℤ) = PowerSeries.C 12 := by simp
  have c50 : (50 : PowerSeries ℤ) = PowerSeries.C 50 := by simp
  have c68 : (68 : PowerSeries ℤ) = PowerSeries.C 68 := by simp
  have c86 : (86 : PowerSeries ℤ) = PowerSeries.C 86 := by simp
  rw [c12, c50, c68, c86]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_C,
      PowerSeries.coeff_zero_mul_X]
    norm_num [answer]
  | succ n =>
    cases n with
    | zero =>
      simp only [map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_C,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_zero_mul_X]
      norm_num [answer]
    | succ n =>
      simp only [map_add, map_sub,
        PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_C]
      unfold answer
      split_ifs <;> norm_num only [Nat.cast_add, Nat.cast_one] <;> first | contradiction | omega


theorem series_iff (f : ℕ → ℤ) :
    (PowerSeries.mk f * (1 - PowerSeries.X)^2 =
      PowerSeries.X^13 + 12*PowerSeries.X^3 + 50*PowerSeries.X^2 -
        68*PowerSeries.X + (86 : PowerSeries ℤ)) ↔ ∀ n, f n = answer n := by
  have hn : (1 - (PowerSeries.X : PowerSeries ℤ))^2 ≠ 0 := by
    intro h
    have hh := congrArg PowerSeries.constantCoeff h
    simp only [map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, map_zero,
      sub_zero, one_pow, one_ne_zero] at hh
  constructor
  · intro h n
    have hh := mul_right_cancel₀ hn (h.trans answer_series.symm)
    have hc := congrArg (PowerSeries.coeff n) hh
    simpa only [PowerSeries.coeff_mk] using hc
  · intro h
    have hf : f = answer := funext h
    rw [hf]
    exact answer_series

#print axioms series_iff
#print axioms answer_series
end A097399Series
