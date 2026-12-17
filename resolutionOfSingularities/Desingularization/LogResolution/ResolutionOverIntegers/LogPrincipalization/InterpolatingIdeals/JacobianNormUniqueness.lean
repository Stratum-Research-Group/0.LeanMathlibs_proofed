import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistLiftIndependence
import Mathlib.Data.Finsupp.Encodable
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals

namespace JacobianCountability

instance instCountableMvPolynomial {ι R : Type*} [Countable ι] [Countable R] [CommSemiring R] :
    Countable (MvPolynomial ι R) :=
  by unfold MvPolynomial; exact AddMonoidAlgebra.coeff_injective.countable

end JacobianCountability

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
