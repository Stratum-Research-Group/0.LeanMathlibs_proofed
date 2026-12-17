import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveCharacterizationOfLiesOver
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TiltPointRestriction.CompatibleReduction
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

theorem openMoveCharacterization {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.OpenMoveCharacterizationOnLinkedChartProductData Vp Λ kb :=
  openMoveCharacterization_of_liesOverIff Vp Λ kb (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.liesOver_iff_hasCompatibleReduction Vp Λ kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
