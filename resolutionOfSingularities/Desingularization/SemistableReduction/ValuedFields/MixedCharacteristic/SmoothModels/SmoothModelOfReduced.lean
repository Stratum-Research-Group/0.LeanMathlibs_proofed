import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SmoothModels.SmoothModel
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AlgebraicallyClosedValued
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GaussNormBounds.HenselianInvariance
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound

theorem existsSmoothModelOfReduced : ReductionImplications.ReductionSteps.ExistsSmoothModelOfReduced.{u} :=
  fun hN hRet hRC _ hA2 hA3 p _ k _ _ Ω _ _ _ w hc hG hp ϑ h1 h2 => by
  have : IsAlgClosed k := hG.1
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  exact existsSmoothModel h1 h2 (hN p k Ω w hc hG hp) (hRet p k Ω w hc hG hp ϑ h1 h2)
    (hRC p k Ω w hc hG hp) (hA2 p k Ω w hc hG hp ϑ h1 h2) (hA3 p k Ω w hc hG hp ϑ h1 h2)
    (ValuedFieldExtensions.AlgebraicallyClosedValuedField.isHenselian_iff_exists_root (Or.inr hG)) (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ThinThickDichotomy.isIso_of_isAlgClosedNontrivialCountableValued (Or.inr hG)) (ValuationCharts.ChartConstruction.refine hG)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.CountBound
