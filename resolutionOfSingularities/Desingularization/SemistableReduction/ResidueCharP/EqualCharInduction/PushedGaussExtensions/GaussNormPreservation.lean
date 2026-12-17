import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutionsOfBounded
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointTransitionAtBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BoundedSolutionExistence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GenericInverseSolutions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRangeOfMonomialUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ImageTranscendentals
import Desingularization.SemistableReduction.ResidueCharP.EqualCharAmbientFields.CharPOpenGround
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.HahnFields.StandingHypotheses
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamily
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldParameters
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFieldIsFull
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedFamilyOfCompatibleMap
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.HahnInductionDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.GaussStartFamilyDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.TowerWithBound
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.BackwardStabilityDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.PushedGaussExtensions.PushedEmbeddingDefs
import Desingularization.SemistableReduction.ResidueCharP.EqualCharInduction.RadiusShifts.LargeCompleteAmbientField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace PushedFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies
section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {gr : Desingularization.SemistableReduction.LevelIdeals.RankOneBase kk} [Desingularization.SemistableReduction.EqualCharHahnFields.GroundWithCoefficientField gr] {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → ParameterFamily (adjoinParams K₀ T) a}
  {ℓA : Fin nA → EntireLetter gr.Eb (restrictValuation (normValuation _) (adjoinParams K₀ T)) (AbsorbingWords.RealHahnSeriesField κ) 1} {X : ChartTower p (adjoinParams K₀ T) a FF ℓA}

theorem phiPreservesGaussNorm_of_hypotheses (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) (Y : PushedEmbedding X) (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) : FamilyAndInversePreserveGaussNorm Y := by
  obtain ⟨hBig, hC⟩ := hLargeCompleteAmbientField kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  haveI : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  have := hC
  have : IsAlgClosed (AbsorbingWords.RealHahnSeriesField κ) := AbsorbingWords.hahnField_isAlgClosed κ
  have hw : ValuationCharts.GroundFields.IsGround gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _) := hBig.ground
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
    (GenericSolutions.existsGenericSolution_of_bounded_of_generic Y (GenericSolutions.existsBoundedSolution hBig H.ga Y) (GenericSolutions.solutionsGeneric hBig H.ga Y))
    (GenericSolutions.existsGenericInverseSolution_of_bounded_of_generic Y (GenericSolutions.existsBoundedInverseSolution hBig H.ga Y) (GenericSolutions.inverseSolutionsGeneric hBig H.ga Y))
    (GenericSolutions.GaussBound.isGaussTuple_normalizedParameter Y)

theorem familyPreservesGaussNorm_of_hypotheses (hLargeCompleteAmbientField : Desingularization.SemistableReduction.EqualCharacteristicReduction.EquivariantTranslation.LargeCompleteAmbientField.{u})
    (hDv : Desingularization.SemistableReduction.EqualCharHahnFields.ForallStandingHypotheses.{u} fun _ _ gr _ κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (AbsorbingWords.RealHahnSeriesField κ) (normValuation _)) (Y : PushedEmbedding X)
    (H : PushedFamilyHypotheses K₀ T a FF ℓA X Y) : FamilyPreservesGaussNorm Y :=
  familyPreservesGaussNorm_of_familyAndInverse (phiPreservesGaussNorm_of_hypotheses hLargeCompleteAmbientField hDv Y H)

end
end PushedFamily
end Desingularization.SemistableReduction.EqualCharacteristicReduction.PushedFamily
