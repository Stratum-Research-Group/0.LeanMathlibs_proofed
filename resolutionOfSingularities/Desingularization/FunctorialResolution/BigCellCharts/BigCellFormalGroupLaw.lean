import Desingularization.FunctorialResolution.BigCellCharts.BigCellCharts
import Desingularization.Functorial.FormalGroupActions.FormalGroupActions
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.FunctorialResolution.BigCellCharts

universe u

open MvPowerSeries Desingularization.SemistableReduction.BallPresentations Desingularization.Functorial.FormalGroupActions

noncomputable def bigCellFormalGroupLaw {k : Type u} [Field k] {N : ℕ} (L : List (Finset (Fin N × Fin N)))
    (hP : IsClosedDisjointFamily L) : Desingularization.Functorial.FormalGroupActions.FormalGroupLaw k (Position L) where
  mul := formalLaw L
  constantCoeff_mul := constantCoeff_formalLaw L hP
  unit_right := formalLaw_unit_right L hP
  unit_left := formalLaw_unit_left L hP
  assoc := formalLaw_assoc L hP

end Desingularization.FunctorialResolution.BigCellCharts
