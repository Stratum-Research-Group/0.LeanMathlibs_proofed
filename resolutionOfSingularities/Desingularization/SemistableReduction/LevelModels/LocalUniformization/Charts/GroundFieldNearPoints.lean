import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PointLiftingAlongRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.NearPointExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselNewtonMultivariate
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem pointLiftingAlongRefinement_of_isGround (hg : IsGround k Ω w) : PointLiftingAlongRefinement k Ω w :=
  pointLiftingAlongRefinement_of_henselNewtonMultivariate (isAdmissibleBase hg) (chartHasStandardPresentation hg) (dualDerivationsExist hg) (monomialProperties hg) (existsUniquePointWithCoordinates_of_isGround hg)
    fun _ _ _ _ v hv => HenselianValuations.henselNewtonMultivariate_of_isAdmissibleBase hv (HenselianValuations.HenselizationAndKrasner.henselizationIsImmediateField hv)

theorem nearPointExtendsToField_of_isGround (hg : IsGround k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : NearPointExtendsToField k Ω w :=
  nearPointExtendsToField_of_pointLiftingAlongRefinement (isAdmissibleBase hg) (pointLiftingAlongRefinement_of_isGround hg) (nearPointsLipschitz_of_isGround hg) (logJacobianExistsAndMultiplicative_of_isGround hg hDiv)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields
