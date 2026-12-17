import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.ClosedUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChartSupplement
section

universe u

section

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

end

end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.ChartCoordIsUnitOrPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (p : ℕ) [Fact p.Prime]
  (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (R : Subalgebra k K), R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A → ∀ i, c.C.α i ≠ 0 →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R ((c.σ (c.C.coord i) : c.A) : K) ∨ _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries.PrimeFactorization.IsPrimeElementIn R ((c.σ (c.C.coord i) : c.A) : K)

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PrimeElementsInChartSupplement
