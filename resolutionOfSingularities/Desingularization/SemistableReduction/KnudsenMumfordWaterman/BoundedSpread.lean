import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.PartialSumSquares
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntPartialSums

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem tightSimplexBoundedSpread_of_tightSimplexPartialSumsStepOfEq (h20 : NotTightOfSmallerCombination) (hChartCoeffsOfCombination : ChartCoeffsOfCombination) (h2 : TightSimplexPartialSumsStepOfEq) : TightSimplexBoundedSpread := by
  intro n r D hD i ρ R hch S hS p hp p' hp'
  exact ⟨abs_markedCoeff_sub_le_one_of_isTight h20 hChartCoeffsOfCombination hD hch hS hp hp', h2 n r D hD i ρ R hch S hS p hp p' hp'⟩

end Desingularization.SemistableReduction.RationalConeComplexes
