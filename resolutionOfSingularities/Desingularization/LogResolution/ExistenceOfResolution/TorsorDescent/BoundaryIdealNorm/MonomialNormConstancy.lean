import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.MonomialNormConstancy
open scoped BigOperators
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.MonomialNormConstOnOpenBall : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (j j' : c.S →+* WittVector p O)
    (τ τ' : Fin c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' : ℝ) < 1 →
    Q.seminorm (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K)) =
      P.seminorm (algebraMap K K' ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : K))

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.MonomialNormConstancy
