import Mathlib
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodEtaleInvariance
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale

universe w u

namespace Foliation.AllRanks.Local.GoodLocus

theorem isStronglyGood_extendedDerivations_iff_of_localIndEtale_localTarget : IndEtaleLocalExtensionStronglyGoodIff.{w,u} := by
  intro k _ O O' _ _ _ _ _ _ _ _ h
  have : IsRegularLocalRing O' := (Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular O O' h).1
  exact isStronglyGood_extendedDerivations_iff_of_localIndEtale k O O' h

end Foliation.AllRanks.Local.GoodLocus
