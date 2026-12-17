import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace StrictNormalCrossings
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves

theorem isLocalRing_point {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : FunctionFieldModel S k K) (x : S) : IsLocalRing (M.point x) :=
  IsLocalRing.of_surjective' (AffineCharts.stalkEquivPoint M x).toRingHom (AffineCharts.stalkEquivPoint M x).surjective

end StrictNormalCrossings
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
