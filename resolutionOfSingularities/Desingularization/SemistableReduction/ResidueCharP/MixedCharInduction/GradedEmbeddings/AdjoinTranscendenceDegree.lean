import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TranscendenceDegreeOfAdjoin
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ChartPolynomialRing
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ThetaCoordinate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselizationImage
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionLaws
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.HenselianActionSubring
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GaussTupleMul
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ShiftActionInverse
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.IsometricShiftAction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ParameterFamilyExtension
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.AdjoinParams
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open Set
open MvPolynomial
open IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction hiding essFiniteType_sup_adjoin trdeg_sup_adjoin_finite
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k κ : Type u} [Field k] [Field κ] [TeichmullerSeries.Parameters κ] [Algebra k (OfResidueField κ)]

theorem trdeg_sup_adjoin_lt_countable {K : IntermediateField k (OfResidueField κ)} (hK : Algebra.EssFiniteType k K)
    (S : Set (OfResidueField κ)) (hS : S.Finite) :
    Algebra.trdeg k (K ⊔ adjoin k S : IntermediateField k (OfResidueField κ)) < Cardinal.aleph0 := by
  have hfg : (K ⊔ adjoin k S).FG :=
    fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS)
  have : Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k (OfResidueField κ)) :=
    essFiniteType_iff.2 hfg
  exact trdeg_lt_aleph0 k _

theorem essFiniteType_sup_adjoin_of_finite {K : IntermediateField k (OfResidueField κ)} (hK : Algebra.EssFiniteType k K)
    (S : Set (OfResidueField κ)) (hS : S.Finite) :
    Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k (OfResidueField κ)) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS))

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.HenselianShiftAction
