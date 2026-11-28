import MaskChoices

namespace OMA.S_oeis_a400778

set_option maxHeartbeats 200000000
set_option maxRecDepth 32768

theorem first_choice_bijective_2 :
    Function.Bijective (fun i : Fin 2 => firstChoice 2 i.val) := by decide +kernel
theorem first_choice_bijective_3 :
    Function.Bijective (fun i : Fin 4 => firstChoice 3 i.val) := by decide +kernel
theorem first_choice_bijective_4 :
    Function.Bijective (fun i : Fin 8 => firstChoice 4 i.val) := by decide +kernel

theorem mask_choice_bijective_2 :
    Function.Bijective (fun i : Fin 8 => maskChoice 2 i.val) := by decide +kernel
theorem mask_choice_bijective_3 :
    Function.Bijective (fun i : Fin 32 => maskChoice 3 i.val) := by decide +kernel
theorem mask_choice_bijective_4 :
    Function.Bijective (fun i : Fin 128 => maskChoice 4 i.val) := by decide +kernel

noncomputable def firstChoiceEquiv2 : Fin 2 ≃ Placement 2 1 :=
  Equiv.ofBijective _ first_choice_bijective_2
noncomputable def firstChoiceEquiv3 : Fin 4 ≃ Placement 3 1 :=
  Equiv.ofBijective _ first_choice_bijective_3
noncomputable def firstChoiceEquiv4 : Fin 8 ≃ Placement 4 1 :=
  Equiv.ofBijective _ first_choice_bijective_4
noncomputable def maskChoiceEquiv2 : Fin 8 ≃ NewChoice 2 :=
  Equiv.ofBijective _ mask_choice_bijective_2
noncomputable def maskChoiceEquiv3 : Fin 32 ≃ NewChoice 3 :=
  Equiv.ofBijective _ mask_choice_bijective_3
noncomputable def maskChoiceEquiv4 : Fin 128 ≃ NewChoice 4 :=
  Equiv.ofBijective _ mask_choice_bijective_4

#print axioms firstChoiceEquiv4
#print axioms maskChoiceEquiv4
end OMA.S_oeis_a400778
