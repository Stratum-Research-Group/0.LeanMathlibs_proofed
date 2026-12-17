import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.ChartChangeNearness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CoordinateMonomialFactorization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.WindowDictionaries Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap

universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] {π : IdealSheaf k K}

theorem subalgebra_le_of_mem_spec {U : PointSpace k K} (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) {R : Subalgebra k K} (hR : R ∈ spec c.A) : c.A ≤ R := by
  obtain ⟨q, -, rfl⟩ := hR
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt _ _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartResidueMap
