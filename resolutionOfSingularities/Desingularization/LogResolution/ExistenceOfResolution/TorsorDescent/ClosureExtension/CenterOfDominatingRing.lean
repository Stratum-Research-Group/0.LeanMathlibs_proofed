import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.CenterOfDominatingRing
open scoped BigOperators
section
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.isCenterOf_of_dominates {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k L} {R R0 : Subalgebra k L} (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R0 :=
  ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1,
    ⟨fun hlt hu => (hc.2 f (hd.1 hf)).2.mp hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩,
     fun hnu => (hc.2 f (hd.1 hf)).2.mpr (hd.2 ⟨hf, hnu⟩).2⟩⟩⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension.CenterOfDominatingRing
