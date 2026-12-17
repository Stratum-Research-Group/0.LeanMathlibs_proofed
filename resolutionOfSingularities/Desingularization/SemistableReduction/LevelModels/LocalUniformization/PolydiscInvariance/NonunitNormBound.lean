import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.IsometricEmbeddings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def NormBoundOfNonunitsAtLocalization : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (η : SeminormPoint vk K) (A : Subalgebra vk.integer K) (p : Ideal A),
  A.FG → p.IsPrime → η.HasCenter (localizationAt A p) → NonunitsBoundedAwayFromOne η (localizationAt A p)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
