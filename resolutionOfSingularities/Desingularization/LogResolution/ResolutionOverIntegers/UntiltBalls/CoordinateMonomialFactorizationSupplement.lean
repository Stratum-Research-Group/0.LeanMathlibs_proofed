import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CoordinatePrimeIdeal.UnitOrPrime
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SamePointAndCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorization
namespace Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorizationSupplement
section

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.subalgebra_le_of_mem_spec {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A) : c.A ≤ R := by
  obtain ⟨q, -, rfl⟩ := hR
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt _ _

end

end Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorizationSupplement
