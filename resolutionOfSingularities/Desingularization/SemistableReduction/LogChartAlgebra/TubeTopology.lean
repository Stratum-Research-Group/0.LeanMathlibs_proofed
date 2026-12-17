import Desingularization.SemistableReduction.LogChartAlgebra.ValuationSpaceCompactness
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.TubeTopology
universe u
variable (k : Type u) [Field k]

theorem tubeTopology_of_tubePointsSeparated (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : NormalizedBlowupModelProperties k) (hsep : TubePointsSeparatedByIdealNorms k) : TubeTopology k where
  cont := fun hM hJ => continuousOn_idealNorm_of_isModel hv hi hp hm hsep hM hJ
  cont_open := fun hM hVW hJ => continuousOn_idealNorm_inter_tube_of_isModel_of_isOpenIn hv hi hp hm hsep hM hVW hJ
  cont_fun := fun hM hA hAW hf => continuousOn_apply_of_mem_chart hv hi hp hm hsep hM hA hAW hf
  compact := fun hM hVW => isCompact_inter_tube_of_isModel_of_isOpenIn hv hi hp hm hM hVW
  lcompact := valuationSpaceCompact_of_tubePointsSeparated hv hi hp hm hsep

end Desingularization.SemistableReduction.BirationalAlgebra
