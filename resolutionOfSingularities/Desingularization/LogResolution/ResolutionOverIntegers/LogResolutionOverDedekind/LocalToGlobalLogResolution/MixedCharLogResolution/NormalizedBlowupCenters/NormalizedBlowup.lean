import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalizedBlowupModification
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalVarietyAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupProperties
universe u
variable (k : Type u) [CommRing k]

theorem normalizedBlowupProperties_of_torusGradingAxioms (hb : SpecAxioms k) (hg : TorusGradingAxioms k) (hi : IdealSheafAxioms k) (hnf : NormalizationIsFiniteChart k) (hni : NormalizationIsHomogeneous k) : NormalizedBlowupProperties k :=
  have hv : NormalVarietyAxioms k := normalVarietyAxioms k hb hg
  { blc_chart := fun hA hS => isNormalAffineChart_normalizedBlowupChart_and_isHomogeneous hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_and_le_iff_of_mem hb hv hi hW hJ hR hS
    var := fun hW hJ => isNormalVariety_and_isModification_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_mem_normalizedBlowup_of_dominates hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt_of_mem hb hv hi hW hJ hR
    res := fun hW hJ hV => normalizedBlowup_eq_setOf_dominates_and_isOpenSubspace hb hv hnf hni hg hW hJ hV
    congr := fun h => normalizedBlowup_eq_of_forall_mem_eq h }

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
