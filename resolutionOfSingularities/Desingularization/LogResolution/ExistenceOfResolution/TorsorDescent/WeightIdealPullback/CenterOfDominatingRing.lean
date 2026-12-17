import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.CenterOfDominatingRing
section
universe u

section
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
  [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.isUnitIn_mono {R R' : Subalgebra k K} (h : R ≤ R') {f : K} (hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' f :=
  ⟨h hu.1, hu.2.1, h hu.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.isCenterOf_of_dominates {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K} {R R' : Subalgebra k K} (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R') (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R := by
  refine ⟨le_trans hd.1 hP.1, fun f hf => ⟨(hP.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hP.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.isUnitIn_mono hd.1 hu)
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

end
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback.CenterOfDominatingRing
