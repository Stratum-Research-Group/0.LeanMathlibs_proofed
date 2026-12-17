import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SmoothModels.NormalModel
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AlgebraicallyClosedValued
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound

open Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.ValuationCharts.ChartConstruction (transcendental)

theorem existsSmoothModelOfNormal : ReductionImplications.ReductionSteps.ExistsSmoothModelOfNormal.{u} := fun hK1 hC p _ k _ _ Ω _ _ _ w hc hG hp =>
  have : IsAlgClosed k := hG.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
  existsNormalModel (ValuationCharts.ChartConstruction.exists_standard_form hG) (ValuationCharts.ChartConstruction.dual hG) (hK1 p k Ω w hc hG hp)
    (ChartExpansion.SemistableModelExistence.leadingCoeff_valuation hG) (hC p k Ω w hc hG hp)
    (exchangeCondition_semistableReduction (transcendental hG) (ValuedFieldExtensions.AlgebraicallyClosedValuedField.hensel_newton (transcendental hG)) separable_jacobian_criterion (ChartExpansion.SemistableModelExistence.exists_distant_primitiveElement hG))
    (approximate_root_lift (transcendental hG) (ChartExpansion.SemistableModelExistence.leadingCoeff_valuation hG) (ValuationCharts.ChartConstruction.monotone hG))
    (ChartExpansion.SemistableModelExistence.isSemistable_of_baseChange hG) (ChartExpansion.SemistableModelExistence.uniformizer_dvd_of_coeffCount hG) (ValuationCharts.ChartConstruction.refine hG)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
