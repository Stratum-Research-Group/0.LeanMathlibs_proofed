import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.StarSubdivisionDescription
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.StarBlowupChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K}
  {V : PointSpace k K} {m : ℕ} {t : Fin m → k}

theorem algebraMap_mem_pull_of_goodSet (hGoodLogSettingParams : IsGoodLogSettingWithParameters t X π₀ V) : ∀ R' ∈ V, ∀ i, algebraMap k K (t i) ∈ pullback X π₀ R' := by
  intro R' hR' i
  obtain ⟨R₀, hR₀, hdom⟩ := hGoodLogSettingParams.1.2.2.2.1 R' hR'
  exact Submodule.subset_span ⟨R₀, hR₀, hdom, hGoodLogSettingParams.2 R₀ hR₀ i⟩

theorem algebraMap_mem_pull_of_spec_subset (hGoodLogSettingParams : IsGoodLogSettingWithParameters t X π₀ V) {A : Subalgebra k K} (hAV : spec A ⊆ V) :
    ∀ R' ∈ spec A, ∀ i, algebraMap k K (t i) ∈ pullback X π₀ R' :=
  fun R' hR' i => algebraMap_mem_pull_of_goodSet hGoodLogSettingParams R' (hAV hR') i

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.StarSubdivision
