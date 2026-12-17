import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependence
section
universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependent (k : Type u) [CommRing k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] (p : ℕ) [Fact p.Prime] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K)
    (U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀)
    (R : Subalgebra k K), R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A → R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c₀.A → (1 : K) ∉ π R →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (j j' : c.S →+* WittVector p O) (j₀ j₀' : c₀.S →+* WittVector p O) (τ τ' : Fin c.n → O)
    (τ₀ τ₀' : Fin c₀.n → O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c.C j τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c.C j' τ' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c₀.C j₀ τ₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V c₀.C j₀' τ₀' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt V c j R → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt V c₀ j₀ R → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j j₀ → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint c c₀ j' j₀' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j₀ j₀' → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀' < 1 →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j j' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c₀.C j₀ j₀'

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra.ChartDistanceIndependence
