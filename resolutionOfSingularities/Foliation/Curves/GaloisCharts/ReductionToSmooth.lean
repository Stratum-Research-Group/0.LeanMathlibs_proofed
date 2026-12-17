import Foliation.Curves.GaloisCharts.ReductionToSmoothOfWeakResolution
import ResolutionCharZero.MainTheorem

namespace Foliation.Curves.GaloisCharts

universe u

theorem reductionToSmoothSuffices : ReductionToSmoothSuffices.{u} :=
  reductionToSmoothSuffices_of_weakResolution Hironaka.weakResolutionOfSingularitiesCharZero_holds

end Foliation.Curves.GaloisCharts
