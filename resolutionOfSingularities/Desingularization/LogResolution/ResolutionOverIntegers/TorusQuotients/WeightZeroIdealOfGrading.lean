import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroLocalGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable (k : Type u) [CommRing k]

theorem weightZeroIdealIsAdmissible_of_gradingProperties (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k)
    (hI : IdealSheafProperties k) (hM : ModelProperties k) : WeightZeroIdealIsAdmissible k :=
  weightZeroIdealIsAdmissible_of_locallyHomogeneouslyGenerated k hM hI (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hb hk)
    (weightZeroIdealLocallyHomogeneouslyGenerated_of_gradingProperties k hb hv hk hnf hni hgr hI hM (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hb hk))

theorem weightZeroIdealNormEqPow_of_gradingProperties (hb : ChartAxioms k) (hv : VarietyProperties k) (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hgr : GradingProperties k)
    (hI : IdealSheafProperties k) (hM : ModelProperties k) : WeightZeroIdealNormEqPow k :=
  weightZeroIdealNormEqPow_of_idealGeneratedByRootsOfWeightZero k hM (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hb hk)
    (idealGeneratedByRootsOfWeightZero_of_weightZeroMemRange k hb hv hk hnf hni hgr hI hM (radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty k hb hk) (gradingWeightZeroMemRange k))

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
