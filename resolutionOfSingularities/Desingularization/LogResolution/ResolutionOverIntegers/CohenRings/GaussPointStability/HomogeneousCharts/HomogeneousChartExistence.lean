import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart (HasWeight IsWeightInvariant weightIdeal weightIdealRangeProduct weightZeroPart principalIdeal positiveOrthant InvariantChartSetting GradedChartDecomposition)
universe u

theorem parametersInBoundaryIdeal_away {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
    [IsScalarTower k K' K''] [FaithfulSMul k K''] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ}
    {c f : K'} (hT : InvariantChartSetting p T E r c f) {m : ℕ} {t : Fin m → k} (hN : ParametersInBoundaryIdeal (K' := K') t E f) {s : K'}
    (hs : algebraMap K' K'' s ∈ E) (hs0 : algebraMap K' K'' s ≠ 0) :
    ParametersInBoundaryIdeal (K' := K') t (away E (algebraMap K' K'' s)) f := by
  have hsp := (hB.away_chart hT.chart hs hs0).2
  intro R hR i
  rw [hsp] at hR
  exact hN R hR.1 i

theorem blowupIsLogRegularOnInvariantChart_of_monomialChartIsLogRegular {k : Type u} [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (_hGL : GradedChartDecomposition k) (hH : ExistsHomogeneousChartData k)
    (hBl : BlowupCoveredByMonomialCharts k) (hU : MonomialChartIsLogRegular k) (hD : MonomialChartTraceIsLogRegular k) (hO : IsLogRegularAtUnitLocus k) : BlowupIsLogRegularOnInvariantChart k := by
  intro p _ κ _ _ red ee m sb t ph hW hp K' K'' _ _ _ _ _ _ _ _ T E r c f hK hTn R hR R'' hR''
  by_cases hu : IsUnitIn R'' (algebraMap K' K'' f)
  · exact hO p κ red ee m sb t ph hW hp K' K'' T E r c f hK R hR R'' hR'' hu
  have hR''0 := hR''
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := hR''0
  rw [Set.mem_singleton_iff] at hR0; subst hR0
  have hER : E ≤ R0 := ((hB.spec_iff).1 hR).2.1
  have hfR : algebraMap K' K'' f ∈ nonUnitsIn R0 :=
    ⟨hER hK.f_mem, fun h => hu (isUnitIn_of_le hdom.1 h)⟩
  have hfR'' : algebraMap K' K'' f ∈ nonUnitsIn R'' := ⟨hdom.1 hfR.1, hu⟩
  obtain ⟨s, hsE, hsR, ⟨H⟩⟩ := hH p κ red ee m sb t ph hW hp K' K'' T E r c f hK hTn R0 hR hfR
  have hs0 : algebraMap K' K'' s ≠ 0 := hsR.2.1
  have hT' := invariantChartSetting_away hB hK hsE hs0
  have hN' := parametersInBoundaryIdeal_away hB hK hTn hsE hs0
  have hR' : R0 ∈ spec (away E (algebraMap K' K'' s)) := by
    rw [(hB.away_chart hK.chart hsE hs0).2]; exact ⟨hR, hsR⟩
  obtain ⟨-, g, hg, hR''g, -⟩ := hBl p κ red ee m sb t ph hW hp K' K'' T _ r c f hT' H R0 hR' R'' hR''
  exact ⟨hU p κ red ee m sb t ph hW hp K' K'' T _ r c f hT' hN' H g hg R'' hR''g hfR'',
    hD p κ red ee m sb t ph hW hp K' K'' T _ r c f hT' hN' H g hg R'' hR''g hfR''⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
