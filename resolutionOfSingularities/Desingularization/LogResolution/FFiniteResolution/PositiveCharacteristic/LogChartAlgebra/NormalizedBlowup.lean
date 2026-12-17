import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupSeparated
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.VarietyProperties
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupProperties_of_normalization (hb : SubalgebraSpecProperties k) (hg : GradedSubalgebraProperties k) (hi : IdealSheafProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) : NormalizedBlowupProperties k :=
  have hv : VarietyProperties k := varietyProperties_of_subalgebraSpecProperties k hb hg
  { blc_chart := fun hA hS => isAffineChart_normalizedBlowupChart hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_and_le_iff_of_eq_spanIn hb hv hi hW hJ hR hS
    var := fun hW hJ => isNormalSeparatedVariety_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_mem_normalizedBlowup_of_dominates hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt hb hv hi hW hJ hR
    res := fun hW hJ hV => normalizedBlowup_of_isOpenIn hb hv hnf hni hg hW hJ hV
    congr := fun h => normalizedBlowup_congr_of_eqOn h }

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
