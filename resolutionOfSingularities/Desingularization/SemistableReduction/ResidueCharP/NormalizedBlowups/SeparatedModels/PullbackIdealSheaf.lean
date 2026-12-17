import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.SeparatedModel
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.SeparatedModels.Domination
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.BlowupModels
open Desingularization.SemistableReduction.SchemeModels Desingularization.RegularLocalRings Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

namespace SectionsImage
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mem_stalkSubalgebra_genericPoint {T : Scheme.{u}} [IsIntegral T] (N : SeparatedModel T vk K) (r : K) : r ∈ N.stalkSubalgebra (genericPoint T) := by
  obtain ⟨w, rfl⟩ := N.bij.2 r
  exact functionFieldMap_mem_stalkSubalgebra_genericPoint N w

end SectionsImage

end Desingularization.SemistableReduction.BlowupModels
