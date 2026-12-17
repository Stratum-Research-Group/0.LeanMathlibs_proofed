import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.TranscendenceBasisReduction
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.SemistableModelExistence.SemistableModel
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AlgebraicallyClosedValued
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.AbhyankarEquality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.SemistableChartExamples
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic

theorem posCharLocalUniformizationMonomialDenominators : type_of% (posCharLocalUniformizationMonomialDenominators_of_hasTranscendenceBasisOfCard.{u}
    (fun p _ k _ _ Ω _ _ _ w hg => by
      have : IsAlgClosed k := hg.1
      have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
      exact ChartExpansion.SemistableModelExistence.semistableModel_exists p hg)
    (fun p _ k _ _ Ω _ _ _ w hg => AbhyankarEqualityTransfer.trdeg_eq_rationalRank_add p hg)
    (fun p _ k _ _ _ n => SemistableModelExistence.exists_semistableModel k p n)) :=
  posCharLocalUniformizationMonomialDenominators_of_hasTranscendenceBasisOfCard.{u}
    (fun p _ k _ _ Ω _ _ _ w hg => by
      have : IsAlgClosed k := hg.1
      have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := Desingularization.SemistableReduction.RegularModels.InfinitePerfectField.instInfinitePerfectFieldOfIsAlgClosed k
      exact ChartExpansion.SemistableModelExistence.semistableModel_exists p hg)
    (fun p _ k _ _ Ω _ _ _ w hg => AbhyankarEqualityTransfer.trdeg_eq_rationalRank_add p hg)
    (fun p _ k _ _ _ n => SemistableModelExistence.exists_semistableModel k p n)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic
