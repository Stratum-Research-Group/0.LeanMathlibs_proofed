import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.SncBlowups.ParameterCoordinates
import Desingularization.SemistableReduction.SncBlowups.FacePointTranscendence
import Desingularization.SemistableReduction.SncBlowups.BoundaryFaces
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentValuation
import Desingularization.SemistableReduction.LogChartAlgebra.BoundaryComponentOfDvr
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

structure BirationalAlgebraFacts : Prop where
  subalgebra_spectrum : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k
  normal_variety : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k
  coherent_ideals : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k
  krull : Desingularization.SemistableReduction.BirationalAlgebra.KrullProperty k
  local_toric_structure : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k
  snc_log_coordinates : Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties k
  dimension_formula : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k

theorem birational_algebra_facts : BirationalAlgebraFacts k := by
  have hD : LogCharts.DimensionFormulaAtPoint k :=
    LogCharts.LogChartProperties.dimensionFormulaAtPoint k
  have hNear : LogCharts.ExistsLogChartNearPoint k :=
    LogCharts.LogChartProperties.existsLogChartNearPoint k
  have hMono : LogCharts.MonomialDivisorUnitTimesMonomial k :=
    LogCharts.LogChartProperties.monomialDivisorUnitTimesMonomial k
  refine
    { subalgebra_spectrum := subalgebraSpectrumProperties k
      normal_variety := ChartProperties.normalVarietyProperties k
      coherent_ideals := ChartProperties.idealSheafAxioms k
      krull := ChartProperties.krullProperty k
      local_toric_structure := ?_
      snc_log_coordinates := ?_
      dimension_formula := hD }
  · exact ToricResolution.ToricProperties.localToricStructure k hNear
      (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k)
      hMono
      (LogCharts.LogChartProperties.noFreeParametersOnStratum k)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.radicalOfFaceComplementIsPrime k)
      (LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k)
      (LogCharts.LogChartProperties.sncIffMonoidFree k)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logBlowupPointReparametrization k)
  · exact Desingularization.SemistableReduction.SingularLocusIdeals.sncLogCoordProperties_of_isNormal
      (Desingularization.SemistableReduction.SingularLocusIdeals.sncLogCoordIsNormal_of_perfectBaseField k)
      hD hNear (LogCharts.LogChartProperties.logChartTaylorExistsUnique k) hMono

end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
