import Foliation.Algebra.EssentiallyEtaleStatements
import Foliation.Algebra.EssentiallyEtaleBasic
import ResolutionCharZero.Coordinates.SmoothRegular

universe u

namespace Foliation.Algebra

theorem essentiallyEtaleOverRegularIsRegular : EssentiallyEtaleOverRegularIsRegular.{u} := by
  intro P B _ _ _ _ _ hloc hB
  have := Curves.Local.Uniformization.formallyEtale_of_essentiallyEtale hB
  have := Curves.Local.Uniformization.essFiniteType_of_essentiallyEtale hB
  have : Module.Flat P B := flat_of_essentiallyEtale hB
  have : IsNoetherianRing B := isNoetherianRing_of_essentiallyEtale hB
  exact Hironaka.isRegularLocalRing_of_flat_formallyUnramified P B

end Foliation.Algebra
