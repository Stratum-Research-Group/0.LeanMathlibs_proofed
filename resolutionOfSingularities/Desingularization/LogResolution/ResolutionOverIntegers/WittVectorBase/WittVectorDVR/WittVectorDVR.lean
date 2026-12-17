import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase

class HasWittVectorDVRStructure (M : Unit) (k : Type u) [CommRing k] : Prop where
  out : ∃ (p : ℕ) (_ : Fact p.Prime) (kb : Type u) (_ : Field kb) (_ : CharP kb p) (_ : PerfectRing kb p)
    (toW : k →+* WittVector p kb), IsWittVectorBase k p kb toW ∧ Function.Surjective toW
  dom : IsDomain k
  dvr : letI := dom; IsDiscreteValuationRing k
  chz : CharZero k

def IsWittVectorDVR (k : Type u) [CommRing k] : Prop := ∃ M : Unit, HasWittVectorDVRStructure M k

end Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase
