import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ComapPrincipalOnBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LocalLiftOverBlowupPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupComapSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem torsorBlowupComap_of_weightZeroIdealIsAdmissible (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hN : NormalizedBlowupProperties k)
    (hNN : NormalizedBlowupIntegrallyClosed k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hK : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k)
    (hQ : WeightZeroIdealIsAdmissible k) : TorsorBlowupComapMem k ∧ TorsorBlowupComapSurjective k ∧ QuotientOpenOfHomogeneousOpen k ∧ MemOfComapEqOfHomogeneousOpen k := by
  have hJb := weightZeroIdealPrincipalOnBlowup_of_normalizedBlowupProperties k hB hV hG hN hI hK hnf hni
  have hTo := existsLocalLiftOverBlowupPoint_of_chartAxioms k hB hV hN hK hnf hQ
  have hPu := idealPrincipalOfComapMemBlowup_of_chartAxioms k hB hV hG hN hI hIc hK hnf hni
  exact torsorBlowupComapMem_and_surjective_and_quotient k hB hV hG hN hNN hK hnf hQ hJb hTo hPu

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
