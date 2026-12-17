import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CompactnessOfNormSphere
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TubeTopologyContinuity
universe u
variable (k : Type u) [CommRing k]

theorem tubeTopologyContinuity_of_idealNormsSeparatePoints (hv : VarietyProperties k) (hi : IdealSheafProperties k) (hp : ValuativePointProperties k) (hm : ModelProperties k) (hsep : IdealNormsSeparatePoints k) : TubeTopologyContinuity k where
  cont := fun hM hJ => continuousOn_idealNorm_normSphere hv hi hp hm hsep hM hJ
  cont_open := fun hM hVW hJ => continuousOn_idealNorm_normSphere_inter_tube hv hi hp hm hsep hM hVW hJ
  cont_fun := fun hM hA hAW hf => continuousOn_toFun_normSphere_inter_tube hv hi hp hm hsep hM hA hAW hf
  compact := fun hM hVW => isCompact_normSphere_inter_tube hv hi hp hm hM hVW
  lcompact := seminormSpaceCompactTubesClosed_of_idealNorms_injective hv hi hp hm hsep

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
