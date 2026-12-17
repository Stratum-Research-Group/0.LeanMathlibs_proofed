import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.HeightOneLocalization
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ModelProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.FrameSpaceModel
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AlgebraicFoundations
noncomputable section
namespace Desingularization.SemistableReduction.RankOneValuations.RankOneValuations.ValuativeCriterion
open Desingularization.SemistableReduction.FiniteNormalization Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsLocalRing
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.FrameModel.FrameSpace
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isRankOneValuation_localizationAt_of_height_le_one (hO : Desingularization.SemistableReduction.RankOneValuations.RankOneValuations.AlgebraicFoundations vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) (P : Ideal R) [hP : P.IsPrime]
    (hh : P.height ≤ 1) (h0 : P ≠ ⊥) : IsRankOneValuation (localizationAt R P) :=
  hO.kr hR P hh h0

end Desingularization.SemistableReduction.RankOneValuations.RankOneValuations.ValuativeCriterion
