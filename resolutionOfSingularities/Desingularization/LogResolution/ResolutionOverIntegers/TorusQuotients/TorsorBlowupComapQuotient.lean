import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousUnitOnFiber
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorWeightZeroRange
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem torsorBlowupComapMem_and_quotient_of_chartAxioms (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupProperties k)
    (hNN : NormalizedBlowupIntegrallyClosed k) (hQ : WeightZeroIdealIsAdmissible k) (hC : ComapBaseMemSpecOfTorsorChart k) (hVE : ExistsValuationOverBlowupPoint k) (hQuotientOfHomogChartIsChart : QuotientOfHomogeneousChartIsChart k)
    (hJP : WeightZeroIdealPrincipalOnBlowup k) (hTO : ExistsLocalLiftOverBlowupPoint k) (hPU : IdealPrincipalOfComapMemBlowup k) :
    TorsorBlowupComapMem k ∧ TorsorBlowupComapSurjective k ∧ QuotientOpenOfHomogeneousOpen k ∧ MemOfComapEqOfHomogeneousOpen k := by
  have hU := existsHomogeneousUnitOnFiber_of_comapBaseMemSpecOfTorsorChart k hB hV hN hC
  have hIn := TorsorBlowupDescent.torsorBlowupComapMem_of_chartAxioms k hB hV hN hNN hQ (comapBaseMemOfTorsorPoint_of_comapBaseMemSpecOfTorsorChart k hC) hJP hTO hPU
  refine ⟨hIn, ?_, ?_, ?_⟩
  · exact TorsorBlowupDescent.torsorBlowupComapSurjective_of_chartAxioms k hB hV hN hQ hIn hVE
  · exact TorsorBlowupDescent.quotientOpenOfHomogeneousOpen_of_chartAxioms k hB hG hU hQuotientOfHomogChartIsChart
  · exact TorsorBlowupDescent.memOfComapEqOfHomogeneousOpen_of_chartAxioms k hB hV hG hN hNN hU (torsorWeightZeroMemRange k)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
