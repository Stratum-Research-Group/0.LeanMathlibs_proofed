import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EventuallyStableToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductCharts
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsToricRefinementEventuallyStable_of_chartExtensions (hMonomialOfConstantNormOnBall : MonomialOfConstantNormOnBall k Ω w) (hP : HenselizationHasPrimitiveHenselRoot k Ω w) (hL : ChartHenselizationIsLocalIdempotent k Ω w) (hU : ChartExtendsAlongHenselRoot k Ω w)
    (hE : ChartExtendsSameResidue k Ω w) (hX : ChartExtendsTranscendentalResidue k Ω w) (hRatRankResTrdegOfGaussExtension : RatRankResTrdegOfGaussExtension k Ω w)
    (hResidueTranscendentalOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w) (hPt : PointExtendsToHenselization k Ω w) : ExistsToricRefinementEventuallyStable k Ω w := by
  have hC := existsProductChartOfGaussTuple hX hRatRankResTrdegOfGaussExtension hResidueTranscendentalOrMinpoly
  exact existsToricRefinementEventuallyStable_of hMonomialOfConstantNormOnBall hP hL hU hE hPt hC

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
