import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremumSupplement
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TubeSupremum.ValuationEqOfIsTiltAt : Prop := ∀ (K' : Type u) [Field K'] [Algebra k K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [Algebra k (WittVector p O)], _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V →
  ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') (x : K') (a b : O), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x a → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x b → V.v a = V.v b

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremumSupplement
