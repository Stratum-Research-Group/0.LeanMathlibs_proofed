import Desingularization.FunctorialResolution.JetTubes.CharacterGradings.GradingsFromHomogeneousVariables
import Desingularization.FunctorialResolution.JetTubes.GenericGroupPoint
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.GroupoidQuotient

universe u

namespace Desingularization.FunctorialResolution.JetTubes

noncomputable section

variable {k : Type u} [Field k] {r L1 : ℕ}
variable (ρ1 : Matrix (Fin L1) (Fin L1) (MvPolynomial (GeneralLinearVariables r) k)) (hρ1 : IsRepresentation ρ1) (M : ℕ)

theorem exists_torus_grading_chartField : GradingOfDiagonalWeights ρ1 hρ1 M := by
  intro hdiag
  refine CharacterGradings.exists_grading_of_homogeneous_variables (extendedCoaction ρ1 hρ1 M) ?_
  rintro (i | u | j)
  · obtain ⟨w, hw⟩ := hdiag i
    exact ⟨w, isWeight_constant_coordinate ρ1 hρ1 M i w hw⟩
  · cases u
    exact ⟨_, isWeight_parameter ρ1 hρ1 M⟩
  · exact ⟨_, isWeight_transverse_coordinate ρ1 hρ1 M j⟩

end

end Desingularization.FunctorialResolution.JetTubes
