import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutionsOfBounded
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.PointTransitionAtBase
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.BoundedSolutionExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericSolutions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.GenericInverseSolutions
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.FullFieldRange
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CompatibleFamily
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LargeCompleteHahnField
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace CompatibleFamilies

section
variable {kk : Type u} [Field kk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField kk] {gr : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {κ : Type u} [Field κ] [Algebra kk κ] [IsAlgClosed κ]
  [Algebra gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)] {p : ℕ} [Fact p.Prime] [CharP kk p]
variable {K₀ : IntermediateField gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)} {j : ℕ} {T : Fin j → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T)) (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a FF ℓA}

theorem familyAndInversePreserveGaussNorm_of_standingHypotheses (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _)) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (H : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyAndInversePreserveGaussNorm Y := by
  obtain ⟨hBig, hC⟩ := hHahnFieldIsLargeAndComplete kk gr κ p H.inf H.hahn
  haveI : IsAlgClosed gr.Eb := gr.ground.1
  haveI : CharP gr.Eb p := charP_of_injective_algebraMap (algebraMap kk gr.Eb).injective p
  have := hC
  have : IsAlgClosed (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.hahnField_isAlgClosed κ
  have hw : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) := hBig.ground
  have hDiv := hDv kk gr κ p H.inf H.hahn
  have hE0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) K₀ := by
    have h := H.elu K₀.val
    rwa [IntermediateField.fieldRange_val] at h
  have hEK : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) :=
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.torusInvariantValuationIsGauss_of_isGround hw hDiv K₀ j T N a H.ess H.ai H.ga fun i => (H.tor i).elim fun t ht => ⟨FF t, ht⟩).2 hE0
  have htr : Algebra.trdeg gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a) < Cardinal.aleph0 :=
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBound.trdeg_adjoinParams_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K₀ T) a).trans_lt (Cardinal.add_lt_aleph0
      (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction.trdeg_adjoinParams_lt_countable_cardinal K₀ T H.ess)
      (Cardinal.natCast_lt_aleph0))
  have ha : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have h := H.ga.1 i
    have : ‖a i‖₊ = 1 := h
    rw [← coe_nnnorm, this]; rfl
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.familyAndInversePreserveGaussNorm_of_solutions hBig htr ha Y (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.pointEqTransitionAtBase hBig Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianIsRestrictedPowerSeries Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.gaussNormOfRestrictedSeries Y)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.extendsCloseToIsometric_of_isLargeExtension hBig hDiv hEK H.ga)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.existsGenericSolution_of_bounded_of_generic Y (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.existsBoundedSolution hBig H.ga Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.solutionsGeneric hBig H.ga Y))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.existsGenericInverseSolution_of_bounded_of_generic Y (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.existsBoundedInverseSolution hBig H.ga Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.inverseSolutionsGeneric hBig H.ga Y))
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.GenericSolutions.GaussBound.isGaussTuple_normalizedParameter Y)

theorem familyPreservesGaussNorm_of_standingHypotheses (hHahnFieldIsLargeAndComplete : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.HahnFieldIsLargeAndComplete.{u})
    (hDv : Desingularization.SemistableReduction.LevelSubrings.ForallHahnGround.{u} fun _ _ gr κ _ _ _ _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial gr.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation _)) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X)
    (H : _root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.StandingHypotheses K₀ T a FF ℓA X Y) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyPreservesGaussNorm Y := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.familyPreservesGaussNorm_of_familyAndInverse (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.familyAndInversePreserveGaussNorm_of_standingHypotheses hHahnFieldIsLargeAndComplete hDv Y H)

end
end CompatibleFamilies
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
