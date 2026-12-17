import Desingularization.FunctorialResolution.JetTubes.JetSetup.StableJacobianGenerators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.JacobianGeneratorNormsOnCharts
import Desingularization.FunctorialResolution.FormalTubes.DilatationUniversality
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem stable_j_generators_of_tube [Desingularization.PerfectBaseField k] (hρ : IsRepresentation S.ρ) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hSA : S.CenterIdealCoactionStable hρ)
    (hL62 : S.SmoothChartsExist) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover) : S.FittingIdealCoactionStable hρ := by
  exact S.stable_j_generators_of_compat_of_perfect hρ hIS hSA fun D hD hS _a _a' ha ha' =>
    PatchAtlas.j_generators_norm_compatible_all (D := D) hρ
      Desingularization.FunctorialResolution.FormalTubes.smoothLiftingAlongComplete hL62 hL63b T6
      (S.initialAlgebra_invariant hρ) hSA hD hS ha ha'

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
