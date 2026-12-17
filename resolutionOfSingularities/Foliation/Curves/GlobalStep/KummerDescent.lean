import Foliation.Curves.GlobalStep.KummerDescentStep
import Foliation.Curves.GlobalStep.KummerLocalFlatness

namespace Foliation.Curves.GlobalStep

universe u

theorem veryGoodOfKummerGood : VeryGoodOfKummerGood.{u} := veryGoodOfKummerGood_of_kummerNormalizationLocallyFlatUnramified kummerNormalizationLocallyFlatUnramified

end Foliation.Curves.GlobalStep
