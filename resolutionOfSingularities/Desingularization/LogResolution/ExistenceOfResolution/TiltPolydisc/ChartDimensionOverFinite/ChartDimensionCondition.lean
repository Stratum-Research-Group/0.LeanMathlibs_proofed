import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ChartDimensionCondition
section
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ZariskiChartDimEqTrdeg (kb : Type u) [CommRing kb] [Finite kb] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra kb K] [FaithfulSMul kb K] (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb K)
    (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U), c.C.g = 0 → Algebra.trdeg kb K = c.n

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ChartDimensionCondition
