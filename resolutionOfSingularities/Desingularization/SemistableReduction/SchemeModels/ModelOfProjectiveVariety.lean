import Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.BaseFieldToSections
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
universe u
attribute [local instance] MvPolynomial.gradedAlgebra

theorem existsModelOfProjectiveVariety (k : Type u) [Field k] : Desingularization.SemistableReduction.SchemeModels.ExistsModelOfProjectiveVariety k := by
  intro X₀ hX
  obtain ⟨hint, N, i, hi⟩ := hX
  have := hint
  let s : X₀ ⟶ Spec (CommRingCat.of k) := i ≫ DegreeZeroModels.projToSpecBaseField k N
  let _ : Algebra k X₀.functionField := (DegreeZeroModels.baseFieldToFunctionField s).toAlgebra
  exact ⟨hint, X₀.functionField, inferInstance, inferInstance, DegreeZeroModels.modelOfMorphismToSpec s,
    fun n hn => DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le s n hn⟩

end Desingularization.SemistableReduction.SchemeModels
