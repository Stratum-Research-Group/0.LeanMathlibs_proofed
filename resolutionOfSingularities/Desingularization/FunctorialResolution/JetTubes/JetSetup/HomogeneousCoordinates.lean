import Desingularization.FunctorialResolution.JetTubes.WeightComponents.WeightExtraction
import Desingularization.SemistableReduction.LogChartAlgebra.HomogeneousSpan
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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open MvPolynomial Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

theorem homogeneous_coordinate (v : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.ambientCoordinate v) := by
  rcases v with i | ⟨⟨⟩⟩ | j
  · exact ⟨S.coordinateWeight hρ i, (S.mem_gradedPiece_iff hρ _ _).2
      (isWeight_constant_coordinate S.ρ hρ S.M i _ (S.diagonal_rep_coordinateWeight hρ i))⟩
  · exact ⟨_, (S.mem_gradedPiece_iff hρ _ _).2 (isWeight_parameter S.ρ hρ S.M)⟩
  · exact ⟨_, (S.mem_gradedPiece_iff hρ _ _).2 (isWeight_transverse_coordinate S.ρ hρ S.M j)⟩

theorem homogeneous_parameter : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) S.tCoordinate := by
  exact S.homogeneous_coordinate hρ (Sum.inr (Sum.inl ()))

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
