import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalityOfNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties
universe u
variable (k : Type u) [CommRing k]

theorem normalizedBlowupProperties_of_normalizationFinite (hb : ChartAxioms k) (hg : GradingProperties k) (hi : IdealSheafProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) : NormalizedBlowupProperties k :=
  have hv : VarietyProperties k := varietyProperties_of_gradingProperties k hb hg
  { blc_chart := fun hA hS => isNormalAffineChart_normalizedBlowupChart hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hS
    var := fun hW hJ => isNormalVariety_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_mem_normalizedBlowup_dominated hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt hb hv hi hW hJ hR
    res := fun hW hJ hV => (normalizedBlowup_of_isOpenSubspace hb hv hnf hni hg hW hJ hV)
    congr := fun h => normalizedBlowup_congr_of_eq_on h }

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
