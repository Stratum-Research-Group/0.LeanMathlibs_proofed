import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationAxioms
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def NormalizationFinite (K : Type u) [Field K] [Algebra k K] : Prop := ∀ {A : Subalgebra vk.integer K}, A.FG → IsFractionSubalgebra A →
  IsAffineChart (GlobalPrincipalization.normalization A) ∧ ∃ T : Set K, T.Finite ∧ (GlobalPrincipalization.normalization A : Set K) = span A T
def NormalizationGradingInvariant (K : Type u) [Field K] [Algebra k K] : Prop := ∀ {j} {G : TorusGrading vk K j} {A : Subalgebra vk.integer K},
  G.IsHomogeneousSubalgebra A → A.FG → IsFractionSubalgebra A → G.IsHomogeneousSubalgebra (GlobalPrincipalization.normalization A)

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
