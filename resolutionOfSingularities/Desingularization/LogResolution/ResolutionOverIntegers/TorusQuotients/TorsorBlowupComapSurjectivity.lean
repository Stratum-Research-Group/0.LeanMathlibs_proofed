import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousChartQuotientIsChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupComapQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem torsorBlowupComapMem_and_surjective_and_quotient (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupProperties k)
    (hNN : NormalizedBlowupIntegrallyClosed k) (hK : KrullDomainProperty k) (hnf : NormalizationFinite k) (hQ : WeightZeroIdealIsAdmissible k) (hJP : WeightZeroIdealPrincipalOnBlowup k)
    (hTO : ExistsLocalLiftOverBlowupPoint k) (hPU : IdealPrincipalOfComapMemBlowup k) :
    TorsorBlowupComapMem k ∧ TorsorBlowupComapSurjective k ∧ QuotientOpenOfHomogeneousOpen k ∧ MemOfComapEqOfHomogeneousOpen k := by
  have hTr := comapBaseMemSpecOfTorsorChart_of_krullDomainProperty k hB hK
  have hVE := existsValuationOverBlowupPoint_of_chartAxioms k hB hG
  have hQuotientOfHomogChartIsChart := quotientOfHomogeneousChartIsChart_of_normalizationFinite k hB hG hK hnf
  exact torsorBlowupComapMem_and_quotient_of_chartAxioms k hB hV hG hN hNN hQ hTr hVE hQuotientOfHomogChartIsChart hJP hTO hPU

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
