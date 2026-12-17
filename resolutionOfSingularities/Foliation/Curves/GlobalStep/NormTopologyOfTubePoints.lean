import Foliation.Curves.GlobalStep.TubePointsCompact

namespace Foliation.Curves.GlobalStep
open Compat.Torification Compat.Patching GlobalStep Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra
universe u
variable (k : Type u) [Field k]

theorem normTopologyProperties_of_modelProperties (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hm : ModelProperties k) (hsep : TubePointsSeparatedByIdealNorms k) : NormTopologyProperties k where
  continuousOn_idealNorm := fun hM hJ => continuousOn_idealNorm_of_isModel hv hi hp hm hsep hM hJ
  continuousOn_idealNorm_inter_tube := fun hM hVW hJ => continuousOn_idealNorm_inter_tube_of_isOpenIn hv hi hp hm hsep hM hVW hJ
  continuousOn_apply_of_mem_chart := fun hM hA hAW hf => continuousOn_valuation_apply_of_mem_chart hv hi hp hm hsep hM hA hAW hf
  isCompact_inter_tube := fun hM hVW => isCompact_inter_tube_of_isModel hv hi hp hm hM hVW
  normalizedTubePointsCompact := normalizedTubePointsCompact_of_modelProperties hv hi hp hm hsep

end Foliation.Curves.GlobalStep
