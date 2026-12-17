import Desingularization.SemistableReduction.StableCharts.BallBoundToricRefinement
import Desingularization.SemistableReduction.StableCharts.GaussProductChart
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsStableToricRefinementOfBallBound (hToricRefinementMonomial : ExistsToricRefinementMonomial k Ω w) (hP : PrimitiveHenselRootExists k Ω w) (hL : ChartHenselizationClosed k Ω w) (hU : ExistsChartOfAdjoinHenselRoot k Ω w)
    (hE : ChartExtendsSameResidueField k Ω w) (hCP : CoordinateIdealsPrime k Ω w) (hX : ChartExtendsTranscendentalResidue k Ω w) (hGaussRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w)
    (hResTranscOrMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w) (hPt : PointExtendsToHenselization k Ω w) : ExistsStableToricRefinementOfBallBound k Ω w :=
  existsStableToricRefinementOfBallBound_of_pointExtends hToricRefinementMonomial hP hL hU hE hCP hPt (existsGaussProductChart hX hGaussRatRankResTrdeg hResTranscOrMinpoly)

end Desingularization.SemistableReduction.FormalFlows
