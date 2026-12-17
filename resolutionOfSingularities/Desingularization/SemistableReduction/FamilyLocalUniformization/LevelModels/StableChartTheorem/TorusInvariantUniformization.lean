import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.FrameTheoremReduction
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.LargeExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableChartTheorem.MonomialDecomposition.DivisorOfMonomialOfLevels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SemistableReductionCriteria.ChartHypotheses
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.LocalUniformizationTorusInvariant
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem localUniformizationAtTorusInvariant_of_posChar (hR : Desingularization.SemistableReduction.PositiveCharUniformization.PosCharLocalUniformizationMonomialDenominators.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.LocalUniformizationAtTorusInvariantImplication.{u} := by
  intro p _ kk _ _ _ g rft hGR hGaussExtensionProperties hStandardFacts n
  obtain ⟨κ, _, _, _, _, hrk, hH⟩ := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.exists_isHahnEmbedding_of_charP g p
  have hO : Desingularization.SemistableReduction.LevelSubrings.IsAmbientField g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding.hahnFieldIsAmbient kk g κ p hrk hH
  have := hO.algc
  have : CharP g.Eb p :=
    charP_of_injective_algebraMap (algebraMap kk g.Eb).injective p
  have hc : CharP (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) p :=
    charP_of_injective_algebraMap (algebraMap g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)).injective p
  have hEm : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.EmbedsValuedFunctionFields g.vE (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsIsometricEmbeddingHahn kk g κ p hrk hH
  have hEL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExtensionPropertyAtEssFiniteType g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extensionPropertyAtEssFiniteType_of_posChar hR g (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) p Fact.out hc hO
  have hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) (Desingularization.SemistableReduction.LevelSubrings.normValuation (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)) :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationCharts.ChartLevels.divisorOfMonomialIsMonomial_of_charP p (Valuation.ext fun c => NNReal.eq (hO.compat c))
  exact @Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.localUniformizationAtTorusInvariant_of_imagesHaveExtensionProperty _ _ g.vE _ _ n (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) _ _ _ _ hEm
    (Desingularization.SemistableReduction.LevelSubrings.isLargeExtension_of_isAmbientField g _ hO).ground hDiv hEL rft hGR hGaussExtensionProperties hStandardFacts.mbd

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
