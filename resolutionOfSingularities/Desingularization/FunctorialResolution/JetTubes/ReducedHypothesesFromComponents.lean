import Desingularization.FunctorialResolution.JetTubes.ReducedHypotheses
import Desingularization.FunctorialResolution.JetTubes.StabilityForAllSetups
import Desingularization.FunctorialResolution.JetTubes.ChartMapsForAllSetups
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

theorem reducedHypothesesForAll_of_components (hJJ : JetCompatibilityForAllSetups.{u}) (hGJ : JetGluingForAllSetups.{u}) (hSJ : JetStabilityForAllSetups.{u}) (hSN : NormalizationStabilityForAllSetups.{u})
    (hPsi : InjectivityPropertyForAll.{u}) (hPt : PointPropertyForAll.{u}) (hCh : ChartPropertyForAll.{u}) : ReducedHypothesesForAll.{u} := by
  intro k _ _ p _ _ A K _ _ _ _ Q q m _ S T6 hρ hchart
  exact ⟨groupAction_output_of_ingredients hJJ hGJ hSJ hSN k A K Q q m S T6 hρ hchart,
    chart_map_for_all hPsi hPt hCh S T6⟩

end Desingularization.FunctorialResolution.JetTubes
