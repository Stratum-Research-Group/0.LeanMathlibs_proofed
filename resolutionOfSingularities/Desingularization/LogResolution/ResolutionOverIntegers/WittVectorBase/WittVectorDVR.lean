import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorBase.WittVectorInstances
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase

section

variable {M : Unit} {k : Type u} [CommRing k]

set_option synthInstance.checkSynthOrder false in
instance HasWittVectorDVRStructure.instIsDomain [h : HasWittVectorDVRStructure M k] : IsDomain k := h.dom

set_option synthInstance.checkSynthOrder false in
instance HasWittVectorDVRStructure.instIsDiscreteValuationRing [h : HasWittVectorDVRStructure M k] : IsDiscreteValuationRing k := h.dvr

set_option synthInstance.checkSynthOrder false in
instance HasWittVectorDVRStructure.instCharZero [h : HasWittVectorDVRStructure M k] : CharZero k := h.chz

set_option synthInstance.checkSynthOrder false in
instance HasWittVectorDVRStructure.instIsNoetherianRing [HasWittVectorDVRStructure M k] : IsNoetherianRing k := inferInstance

end

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase
