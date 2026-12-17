import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.UntiltPointRestrictionMap
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.OpenMovesAndPolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointRestriction.EvaluationOfRestriction
open scoped BigOperators
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointRestriction.restrictUntiltPoint_eval (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K') {x : K} (h : x ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.restrictUntiltPoint (K := K) P').R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.restrictUntiltPoint (K := K) P').η ⟨x, h⟩ = P'.η ⟨algebraMap K K' x, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartRestriction.mem_comapBase.1 h⟩ := rfl
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointRestriction.EvaluationOfRestriction
