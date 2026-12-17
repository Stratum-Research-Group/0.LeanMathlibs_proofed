import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
section

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsCentredAt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (j : c.S →+* WittVector p O) (R : Subalgebra k K) : Prop :=
  ∀ s : c.S, V.v (WittVector.constantCoeff (j s)) < 1 ↔ ((c.σ s : c.A) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DefinesSamePoint {k K : Type u} [CommRing k] [Field K] [Algebra k K] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U U₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (c₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U₀) (j : c.S →+* WittVector p O)
    (j₀ : c₀.S →+* WittVector p O) : Prop :=
  Ideal.span {j (c.C.equation p)} = Ideal.span {j₀ (c₀.C.equation p)} ∧
  ∀ (s s₂ : c.S) (s₀ s₀' : c₀.S),
    ((c.σ s : c.A) : K) * ((c₀.σ s₀' : c₀.A) : K) = ((c.σ s₂ : c.A) : K) * ((c₀.σ s₀ : c₀.A) : K) →
    j s * j₀ s₀' - j s₂ * j₀ s₀ ∈ Ideal.span {j (c.C.equation p)}

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
