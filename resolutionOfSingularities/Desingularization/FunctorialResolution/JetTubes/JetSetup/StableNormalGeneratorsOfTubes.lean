import Desingularization.FunctorialResolution.JetTubes.JetSetup.StableNormalGenerators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.NormalGeneratorNormsOnCharts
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
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem stable_n_generators_of_tube [Desingularization.PerfectBaseField k] (hρ : IsRepresentation S.ρ) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hSA : S.CenterIdealCoactionStable hρ)
    (hL62 : S.SmoothChartsExist) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover) : S.WeightedFittingIdealCoactionStable hρ := by
  exact S.stable_n_generators_of_compat_of_perfect hρ hIS hSA
    (fun _D hD hSt _a _a' ha ha' =>
      PatchAtlas.n_generators_norm_compatible hρ smoothLiftingAlongComplete hL62 hL63b T6
        (S.initialAlgebra_invariant hρ) hSA hD hSt ha ha')

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
