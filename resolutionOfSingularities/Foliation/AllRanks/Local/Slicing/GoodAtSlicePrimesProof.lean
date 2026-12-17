import Foliation.AllRanks.Local.Slicing.CompletionAscent
import Foliation.AllRanks.Local.Slicing.GoodAtChartSlicePrime
import Foliation.AllRanks.Local.Slicing.RegularFibreOfCompletion

universe u

namespace Foliation.AllRanks.Local.Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sliceFoliationGoodAtSlicePrimes_of_closedFibreOfCompletionRegular_of_goodAtSharpSlicePrime (hFib : ClosedFibreOfCompletionRegular k Ω) (hDown : GoodAtSharpSlicePrime k Ω) : SliceFoliationGoodAtSlicePrimes k Ω :=
  sliceFoliationGoodAtSlicePrimes_of_transfers (completedLogDerivationsFreeStronglyGood_of_closedFibreOfCompletionRegular k Ω hFib) (logDerivationsSplitOffTransversal k Ω) hDown goodAtChartSlicePrimeOfSharp

theorem completedLogDerivationsFreeStronglyGood : CompletedLogDerivationsFreeStronglyGood k Ω := completedLogDerivationsFreeStronglyGood_of_closedFibreOfCompletionRegular k Ω (closedFibreOfCompletionRegular k Ω)

theorem sliceFoliationGoodAtSlicePrimes_of_goodAtSharpSlicePrime (hDown : GoodAtSharpSlicePrime k Ω) : SliceFoliationGoodAtSlicePrimes k Ω :=
  sliceFoliationGoodAtSlicePrimes_of_transfers (completedLogDerivationsFreeStronglyGood k Ω) (logDerivationsSplitOffTransversal k Ω) hDown goodAtChartSlicePrimeOfSharp

end Foliation.AllRanks.Local.Slicing
