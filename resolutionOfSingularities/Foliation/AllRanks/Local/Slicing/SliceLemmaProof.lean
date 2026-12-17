import Foliation.AllRanks.Local.Slicing.SliceFoliationRank
import Foliation.AllRanks.Local.Slicing.DescentExtensionHolds
import Foliation.AllRanks.Local.Slicing.DescentContinuity
import Foliation.AllRanks.Local.Slicing.DescentFreeness
import Foliation.AllRanks.Local.Slicing.DescentFromModulePart
import Foliation.AllRanks.Local.Slicing.GoodAtSlicePrimesProof

universe u

namespace Foliation.AllRanks.Local.Slicing

theorem sliceLogDerivationsExtend (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] : SliceLogDerivationsExtend k Ω :=
  sliceLogDerivationsExtend_of_sliceTangent k Ω (sliceTangentExtends k Ω) (sliceExtensionContinuous k Ω) (sliceTangentFree k Ω)

theorem sliceFoliationGoodAtSlicePrimes (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceFoliationGoodAtSlicePrimes k Ω :=
  sliceFoliationGoodAtSlicePrimes_of_goodAtSharpSlicePrime k Ω (goodAtSharpSlicePrime_of_sliceLogDerivationsExtend k Ω (sliceLogDerivationsExtend k Ω))

theorem foliationSliceLemma (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SliceProperties k Ω :=
  foliationSliceLemma_of_goodAtSlicePrimes (sliceFoliationGoodAtSlicePrimes k Ω)

end Foliation.AllRanks.Local.Slicing
