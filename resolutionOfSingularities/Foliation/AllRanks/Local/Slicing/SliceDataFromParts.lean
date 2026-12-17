import Foliation.AllRanks.Local.Slicing.KummerSubfieldHolds
import Foliation.AllRanks.Local.Slicing.SliceValuationGroupResidue

universe u

namespace Foliation.AllRanks.Local.Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sliceData_of_weakGoodness_of_stronglyGoodRenaming (h5 : SliceFieldTruncatedFlow k Ω) (h6 : SliceProperties k Ω) (hVG : SliceLocalizationIsWeaklyVeryGood k Ω) (hGG : FreeStronglyGoodOfUnitRescaling.{u} k) :
    ThirdGradingLowerRankData k Ω :=
  lowerRankData_of_sliceStatements h5 h6 hVG (existsNormalizedWeakKummerData k) hGG (sliceValuation_of_sliceFlow_of_sliceFoliation h5 h6)

end Foliation.AllRanks.Local.Slicing
