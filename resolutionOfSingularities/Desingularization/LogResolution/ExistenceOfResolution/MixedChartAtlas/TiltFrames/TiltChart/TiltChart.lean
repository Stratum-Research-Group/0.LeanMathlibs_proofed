import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.ProductDoubleChartOverData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltWithProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart.TiltChart
universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] {red : Λ →+* kb} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV j}
    (TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red KV j FV) (ek : kb →+* ZMod p) where
  zariskiChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart (k := Λ) (K := KV) FV.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback FV.X FV.π) FV.X
  basePoint : Subalgebra Λ KV
  doubleChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ TD.Kh kb TD.Kb
  productChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.X doubleChart zariskiChart
  tiltDenominator : TD.AAb
  torsorMap : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra p zariskiChart.C productChart.matchedCoords productChart.numUnmatched →+* doubleChart.Rb ⧸ Ideal.span {doubleChart.πRb}

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart.TiltChart
