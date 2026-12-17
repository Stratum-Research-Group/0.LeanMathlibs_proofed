import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupIsNormal
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupChartDescription_of_normalizationFinite (hb : SubalgebraSpectrumProperties k) (hg : GradingProperties k) (hi : CoherentIdealProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) : NormalizedBlowupChartDescription k :=
  have hv : NormalVarietyProperties k := normalVarietyProperties_of_gradingProperties k hb hg
  { blc_chart := fun hA hS => isAffineChart_normalizedBlowupChart_and_isInvariant hnf hni hg hA hS
    charts := fun hW hA hS => mem_normalizedBlowup_and_le_iff_of_isGeneratedOn hb hv hW hA hS
    at_pt := fun hW hJ hR hS => mem_normalizedBlowup_and_le_iff_of_spanIn_eq hb hv hi hW hJ hR hS
    var := fun hW hJ => isNormalVariety_normalizedBlowup hb hv hi hnf hni hg hW hJ
    up := fun hW hJ hR hS hn hd hp => exists_mem_normalizedBlowup_dominated hb hv hi hW hJ hR hS hn hd hp
    of_princ := fun hW hJ hR => mem_normalizedBlowup_iff_isPrincipalAt hb hv hi hW hJ hR
    res := fun hW hJ hV => (normalizedBlowup_of_isOpenIn hb hv hnf hni hg hW hJ hV)
    congr := fun h => normalizedBlowup_congr h }

end Desingularization.SemistableReduction.BirationalAlgebra
