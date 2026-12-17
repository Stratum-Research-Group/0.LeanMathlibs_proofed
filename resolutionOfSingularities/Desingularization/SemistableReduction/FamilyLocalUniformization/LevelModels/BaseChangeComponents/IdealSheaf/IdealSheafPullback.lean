import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.SeparatedModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.Dominance
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

namespace SectionsSubalgebra
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_stalkSubalgebra_genericPoint {T : Scheme.{u}} [IsIntegral T] (N : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel T k K) (r : K) : r ∈ N.stalkSubalgebra (genericPoint T) := by
  obtain ⟨w, rfl⟩ := N.bij.2 r
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.functionFieldMap_mem_stalkSubalgebra_genericPoint N w

end SectionsSubalgebra

end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels
