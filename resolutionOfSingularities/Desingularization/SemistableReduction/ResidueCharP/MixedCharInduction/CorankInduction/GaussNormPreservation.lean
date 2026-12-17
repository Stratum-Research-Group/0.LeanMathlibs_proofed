import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutionsOfBounded
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointTransitionAtBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundedSolutionExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericInverseSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRangeOfMonomialUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.ResidueCharacteristic
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HahnEmbeddings.UniversalHahnDomain
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ImageVariables
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FullnessOfMonomialUniformization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.SolutionsGeneric
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.InverseSolutionsGeneric
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FormalFlows
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StartOverField
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.WordsConditionDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LargeAndComplete
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GradedClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Move
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.ConstantCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.Twist
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.LeastMissingCoefficient
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField AbsorbingWords.hahnField_isAlgClosed
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.LevelIdeals.MixedCharGround gr] {κ : Type u} [Field κ] [TeichmullerSeries.Parameters κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (OfResidueField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (OfResidueField κ)} {j : ℕ} {T : Fin j → OfResidueField κ} {N n nA : ℕ}
  {a : Fin N → OfResidueField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (OfResidueField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem familyAndInversePreserveGaussNorm_of_pushHypotheses (hIsLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) (Y : PushedEmbedding X) (H : PushHypotheses K₀ T a FF ℓA X Y) : FamilyAndInversePreserveGaussNorm Y := by
  obtain ⟨hBig, hC⟩ := hIsLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  have hp1 := Desingularization.SemistableReduction.MixedCharHahnFields.normValuation_natCast_p_lt_one kk (κ := κ) p
  have := hC
  have : IsAlgClosed (OfResidueField κ) := LetterWord.ofResidueFieldIsAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (OfResidueField κ) (normValuation _) := hBig.ground
  have hDiv := hDv kk gr κ p H.inf H.hahn
  have hE0 : HasMonomialLocalUniformization (normValuation _) K₀ := by
    have h := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h
  have hEK : HasMonomialLocalUniformization (normValuation _) (adjoinParams K₀ T) :=
    (torusInvariantValuationIsGauss_of_isGround hw hDiv K₀ j T N a H.ess H.ai H.ga fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩).2 hE0
  have htr : Algebra.trdeg gr.Eb (adjoinParams (adjoinParams K₀ T) a) < Cardinal.aleph0 :=
    (JacobianBound.trdeg_adjoinParams_le (adjoinParams K₀ T) a).trans_lt (Cardinal.add_lt_aleph0
      (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal K₀ T H.ess)
      (Cardinal.natCast_lt_aleph0))
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have h := H.ga.1 i
    have : ‖a i‖₊ = 1 := h
    rw [← coe_nnnorm, this]; rfl
  exact GenericSolutions.familyAndInversePreserveGaussNorm_of_solutions hBig htr ha Y (GenericSolutions.pointEqTransitionAtBase hBig henselianIsRestrictedPowerSeries gaussNormOfRestrictedSeries Y)
    (GenericSolutions.extendsCloseToIsometric_of_isLargeExtension hBig hDiv hEK H.ga)
    (GenericSolutions.existsGenericSolution_of_bounded_of_generic Y (GenericSolutions.existsBoundedSolution hBig H.ga Y) (GaussTupleSolutions.solutionsGeneric_of_isGaussTuple hp1 hBig H.ga Y))
    (GenericSolutions.existsGenericInverseSolution_of_bounded_of_generic Y (GenericSolutions.existsBoundedInverseSolution hBig H.ga Y) (GaussTupleSolutions.inverseSolutionsGeneric_of_isGaussTuple hp1 hBig H.ga Y))
    (GenericSolutions.GaussBound.isGaussTuple_normalizedParameter Y)

theorem familyPreservesGaussNorm_of_pushHypotheses (hIsLargeAndComplete : Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord.IsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.MixedCharHahnFields.ForallHahnEmbeddingOfInfiniteTranscendence.{u} fun _ _ gr κ _ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (OfResidueField κ) (normValuation _)) (Y : PushedEmbedding X)
    (H : PushHypotheses K₀ T a FF ℓA X Y) : FamilyPreservesGaussNorm Y :=
  familyPreservesGaussNorm_of_familyAndInverse (familyAndInversePreserveGaussNorm_of_pushHypotheses hIsLargeAndComplete hDv Y H)

end
end PushedFamily
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
