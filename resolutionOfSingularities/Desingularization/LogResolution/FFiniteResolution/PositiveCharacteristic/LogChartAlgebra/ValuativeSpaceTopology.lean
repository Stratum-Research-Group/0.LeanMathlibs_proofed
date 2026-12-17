import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedTubeCompact
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativeSpaceTopology
universe u
variable (k : Type u) [Field k]

theorem valuativeSpaceTopology (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hsep : IdealNormsSeparateTube k) : ValuativeSpaceTopology k where
  cont := fun hM hJ => continuousOn_idealNorm_normalizedTube_of_isCoherentIdeal hv hi hp hm hsep hM hJ
  cont_open := fun hM hVW hJ => continuousOn_idealNorm_inter_tube_of_isOpenIn hv hi hp hm hsep hM hVW hJ
  cont_fun := fun hM hA hAW hf => continuousOn_toFun_apply hv hi hp hm hsep hM hA hAW hf
  compact := fun hM hVW => isCompact_normalizedTube_inter_tube hv hi hp hm hM hVW
  lcompact := valuationLocusCompact hv hi hp hm hsep

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
