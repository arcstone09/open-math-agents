import Certified
import Series

namespace A097399Research

theorem generating_function :
    PowerSeries.mk a * (1 - PowerSeries.X)^2 =
      PowerSeries.X^13 + 12*PowerSeries.X^3 + 50*PowerSeries.X^2 -
        68*PowerSeries.X + (86 : PowerSeries ℤ) := by
  have h : a = A097399Series.answer := by
    funext n
    exact formula n
  rw [h]
  exact A097399Series.answer_series

#print axioms generating_function
end A097399Research
