import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LocalRefinementOfStableCharts
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.TerminalPoints.LocalUniformizationImpliesResolution
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.EmbeddedLocalUniformization
import Desingularization.LocalUniformization.ResolutionBasic
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.LocalUniformization.ResolutionBasicSupplement
import Desingularization.SemistableReduction.SchemeModels.LogResolutionProperties
import Desingularization.SemistableReduction.SchemeModels.ResolutionFromLocalRefinement
import Desingularization.SemistableReduction.TerminalPoints.LocalUniformizationImpliesResolutionSupplement
import Desingularization.SemistableReduction.LocalRefinement.ConsequencesOfLocalRefinement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LocalRefinementOfStableChartsSupplement

namespace Desingularization.SemistableReduction.LocalRefinement.ResolutionTheorems
universe u
theorem embeddedLocalUniformizationImpliesResolution (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : EmbeddedLocalUniformizationImpliesResolution.{u} :=
  projectiveResolutionOfValuedFunctionFields_of_strong (strongProjectiveResolutionOfValuedFunctionFields_of_existsStableChart h) Desingularization.SemistableReduction.TerminalPoints.valuedFunctionFieldsOfTrdegLE_of_fieldHyp
theorem strongProjectiveResolutionOfPrimeChar (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : StrongProjectiveResolutionOfPrimeChar.{u} :=
  fun k _ _ p _ _ n => strongProjectiveResolutionOfValuedFunctionFields_of_existsStableChart h k p n (strong_embedded_local_uniformization k p n)
theorem resolutionInPositiveCharacteristic (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : ResolutionInPositiveCharacteristic.{u} :=
  fun k _ _ p _ _ n => Desingularization.LocalUniformization.resolutionOfProjectiveVarieties_of_isoOverRegularLocus k n (strongProjectiveResolutionOfPrimeChar h k p n)
theorem strongProjectiveSncResolution (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.SemistableReduction.SchemeModels.LogResolutionIsoOverRegularLocus k n :=
  fun k _ _ p _ _ n =>
    monomialUniformization_and_sncResolution_of_localRefinement (localRefinementUpToDim_of_existsStableChart h) (fun k _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k) k p n
      (strong_embedded_local_uniformization k p n)
theorem sncResolutionOfSeparatedFiniteTypeSchemes (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.SemistableReduction.SchemeModels.LogResolutionOfSeparatedFiniteTypeSchemes k n :=
  fun k _ _ p _ _ n =>
    monomialUniformization_and_separatedResolution_of_localRefinement (localRefinementUpToDim_of_existsStableChart h) (fun k _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k) k p n
      (strong_embedded_local_uniformization k p n)
theorem resolutionOfSeparatedFiniteTypeSchemes (h : Desingularization.SemistableReduction.CubeTranslations.ExistsStableChartAdaptedToAxesInAllAmbients.{u}) : ForallFieldOfPrimeChar.{u} fun k _ _ n => ResolutionOfSeparatedFiniteTypeSchemes k n :=
  fun k _ _ p _ _ n => Desingularization.SemistableReduction.SchemeModels.resolutionOfSeparatedFiniteTypeSchemes_of_localRefinement k n (_root_.Desingularization.SemistableReduction.LocalRefinement.ResolutionTheorems.localRefinementUpToDim h k p n) (Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k)
end Desingularization.SemistableReduction.LocalRefinement.ResolutionTheorems

