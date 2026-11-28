import RegistrationModel
import Bridge

namespace OMA.S_oeis_a097399

theorem model_eq (n : ℕ) : a n = A097399Research.a n := rfl

theorem verified_main :
    PowerSeries.mk a * (1 - PowerSeries.X) ^ 2 =
      PowerSeries.X ^ 13 + 12 * PowerSeries.X ^ 3 +
        50 * PowerSeries.X ^ 2 - 68 * PowerSeries.X + (86 : PowerSeries ℤ) := by
  have h : a = A097399Research.a := funext model_eq
  rw [h]
  exact A097399Research.generating_function

#print axioms model_eq
#print axioms verified_main
end OMA.S_oeis_a097399
