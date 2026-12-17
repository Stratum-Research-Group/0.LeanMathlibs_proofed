import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SncOfSubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatToricBoundaryHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToroidalChartNeighborhoods
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogRegularNeighborhood (ExistsBasicOpenIsSncAtOfBoundaryQuotientIsRegular)

universe u

theorem sncNeighborhoodOfChartAxioms_of_flatToricBoundaryHypotheses (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatToricBoundaryHypothesesOfToricChart.{u})
    (hDF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RingKrullDimEqAddClosedFiberOfFlat.{u}) : ExistsBasicOpenIsSncAtOfBoundaryQuotientIsRegular Λ := by
  intro p _ κ _ _ red ee m sb t ph hW hE hD hR
  intro K _ _ _ π A R S p' hp hpu hA hR0 hSf hg hpπ htπ hSnc
  have hB : ChartAxioms Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.chartAxioms_of_frobeniusLiftBase hW
  by_cases h1 : (1 : K) ∈ π R
  · obtain ⟨s, hsA, hsU, hs⟩ := exists_away_one_mem_of_one_mem hB hA hR0 hg h1
    exact ⟨s, hsA, hsU, fun R' hR' h1' => absurd (hs R' hR') h1'⟩
  obtain ⟨C, hCQ⟩ := hSnc
  obtain ⟨s, hsA, hsU, d, W, α, hL⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.hasToricLogCharts_toricChartStructure hW hE K π A R hA hR0 ⟨S, hSf, hg⟩ ⟨p', hp, hpu, hpπ⟩ htπ
      (Or.inr ⟨C, hCQ⟩) h1 C
  obtain ⟨-, -, -, -, hok, -, -, -, hrad⟩ := hL
  replace hrad : ∀ R' ∈ spec (away A s), radicalIn R' (π R') = radicalIn R' {unitMonomial C.e α} := hrad
  obtain ⟨hpu', ⟨T⟩⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartStructure.nonempty_subalgebraToricChart_of_isEtaleChart hW hok
  refine ⟨s, hsA, hsU, fun R' hR' h1' => ?_⟩
  have hg' := isGeneratedOn_away hB hA hsA hsU.2.1 hg
  have hle : away A s ≤ R' := (hB.spec_iff.1 hR').2.1
  have hmem : unitMonomial C.e α ∈ R' := hle (T.emem α T.αint.1)
  have hnon : unitMonomial C.e α ∈ nonUnitsIn R' := by
    refine ⟨hmem, fun hU => h1' ?_⟩
    have h1r : (1 : K) ∈ radicalIn R' {unitMonomial C.e α} := by
      refine ⟨R'.one_mem, 1, ?_⟩
      have e : (1 : K) ^ 1 = (⟨(unitMonomial C.e α)⁻¹, hU.2.2⟩ : R') • unitMonomial C.e α := by
        show (1 : K) ^ 1 = (unitMonomial C.e α)⁻¹ * unitMonomial C.e α
        rw [pow_one, inv_mul_cancel₀ hU.2.1]
      rw [e]
      unfold spanIn
      rw [SetLike.mem_coe]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    rw [← hrad R' hR'] at h1r
    obtain ⟨-, n, hn⟩ := h1r
    rw [one_pow, hg'.2 R' hR'] at hn
    unfold spanIn at hn
    rw [Submodule.span_eq] at hn
    rw [hg'.2 R' hR']
    exact hn
  exact isSncAt_of_subalgebraToricChart Λ hC hD hR hDF p κ red ee m sb t ph hW K π (away A s) C.Q C.e α hpu' T hCQ hrad
    R' hR' hnon

theorem sncNeighborhoodOfChartAxioms_of_flat_of_formallyEtale (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatOfFlatModRegularElement.{u})
    (hE : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RegularOfFlatFormallyEtaleOverRegular.{0, u}) (hDF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.RingKrullDimEqAddClosedFiberOfFlat.{u}) : ExistsBasicOpenIsSncAtOfBoundaryQuotientIsRegular Λ :=
  sncNeighborhoodOfChartAxioms_of_flatToricBoundaryHypotheses Λ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.flatToricBoundaryHypothesesOfToricChart_of_flat_regular hL hE) hDF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ChartAxioms
