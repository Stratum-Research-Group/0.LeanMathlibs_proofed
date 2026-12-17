import Desingularization.FunctorialResolution.JetTubes.TorusWeights.TorusRegularFunctions
import Desingularization.FunctorialResolution.JetTubes.JetSetup.CoactionProperties
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem mem_grading_iff_isWeight (hρ : IsRepresentation S.ρ) : ∀ l f, f ∈ (S.coactionGrading hρ).pc l ↔ IsWeightVector (S.coaction hρ) l f := by
  unfold coactionGrading
  exact Classical.choose_spec
    (p := fun G : LogRegularModels.TorusGrading k S.AmbientFunctionField (S.jetData.rank + 2) =>
      ∀ l f, f ∈ G.pc l ↔ IsWeightVector (S.coaction hρ) l f) _

theorem graded_generators (hρ : IsRepresentation S.ρ) : S.ExistsHomogeneousGenerators hρ := by
  intro B p Sg hB hp _ hpi hSB hfin hst
  exact TorusWeights.exists_homogeneous_generators (S.coaction hρ) (S.coactionGrading hρ)
    (S.mem_grading_iff_isWeight hρ) B p Sg hB hp hpi hSB hfin hst

end JetSetup

end Desingularization.FunctorialResolution.JetTubes
