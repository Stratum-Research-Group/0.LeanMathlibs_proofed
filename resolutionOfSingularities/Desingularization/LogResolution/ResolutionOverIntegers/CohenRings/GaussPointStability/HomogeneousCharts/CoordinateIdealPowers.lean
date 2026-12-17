import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightZeroMonomialsInIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem pow_notMem_coordinateIdealSet {s : K''} (hs : s ∈ weightZeroPart (K' := K') E) (hsm : s ∉ coordinateIdealSet H) (n : ℕ) : s ^ n ∉ coordinateIdealSet H := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact one_not_mem_coordinateIdealSet H
  | succ n ih =>
    rw [pow_succ]
    exact mul_not_mem_coordinateIdealSet H ((weightZeroPart (K' := K') E).pow_mem hs n) hs ih hsm

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
