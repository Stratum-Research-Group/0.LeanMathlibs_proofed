import LargeCharacteristic.MonicSystem
import LargeCharacteristic.CentreIdealFacts
import LargeCharacteristic.GaugeFacts
import LargeCharacteristic.FormalInverseFunction
import LargeCharacteristic.WeightedInitialForm

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal

variable {σ k : Type*} [Fintype σ] [Field k]

theorem isParameters_iff_isStraightenable (Y : σ → MvPowerSeries σ k) :
    IsParameters Y ↔ IsStraightenable Y :=
  ⟨FormalInverseFunction.isStraightenable_of_isParameters,
    FormalInverseFunction.isParameters_of_isStraightenable⟩

namespace Centre

variable (C : Centre σ k)

theorem value_mul (g h : MvPowerSeries σ k) : C.value (g * h) = C.value g + C.value h := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable C.Y).1 C.isParameters
  rw [C.value_eq_iInf hφ, C.value_eq_iInf hφ, C.value_eq_iInf hφ, map_mul]
  exact WeightedInitialForm.weightInf_mul C.nonneg _ _

end Centre

end LargeCharacteristic

end
