import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegralClosureGluing
import Desingularization.FunctorialResolution.JetTubes.StabilityForAllSetups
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

def IntegralClosureIsoForAll : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m), S.BlowupRingEmbeds

theorem integral_closures_glue_all (hDI : IntegralClosureIsoForAll.{u}) : JetGluingForAllSetups.{u} := by
  intro k _ A K _ _ _ _ Q q m _ S _ _
  exact JetSetup.integral_closures_glue (hDI k A K Q q m S)

end Desingularization.FunctorialResolution.JetTubes
