import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.GradedMaximalLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TranscendenceDegreeDelta
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousLogCoordinates
universe u
variable (k : Type u) [CommRing k]

theorem principal_subset_nonUnitsIn_of_isLocalSubalgebra {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {a : K} (ha : a ∈ nonUnitsIn R) : spanIn R {a} ⊆ nonUnitsIn R := by
  intro z hz
  rw [← hB.nonU_add hL]
  exact Submodule.span_mono (Set.singleton_subset_iff.2 ha) hz

theorem isUpwardClosed_and {K : Type u} [Field K] [Algebra k K] {Q1 Q2 : Subalgebra k K → Prop} (h1 : IsUpwardClosed Q1)
    (h2 : IsUpwardClosed Q2) : IsUpwardClosed (fun A => Q1 A ∧ Q2 A) :=
  fun A B h hA => ⟨h1 A B h hA.1, h2 A B h hA.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
